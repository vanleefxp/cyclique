use proc_macro2::{self as pm2, Literal};
use quote::{format_ident, quote};
use syn::Ident;

use crate::{
    Divisor, ReprType, ReprTypeOrZst,
    repr::{Montgomery, montgomery_constants, repr_literal},
    utils::{mem_path, num_path, ops_path, pat_path},
};

/// A built-in integer type that can take part in an operation with a modulus
/// type.
#[derive(Clone, Copy)]
struct Primitive {
    name: &'static str,
    kind: PrimitiveKind,
}

#[derive(Clone, Copy)]
enum PrimitiveKind {
    /// `Some(bits)` for a fixed-width type, `None` for `usize`.
    Unsigned(Option<u32>),
    /// `Some(bits)` for a fixed-width type, `None` for `isize`.
    Signed(Option<u32>),
}

const PRIMITIVES: [Primitive; 12] = [
    Primitive {
        name: "u8",
        kind: PrimitiveKind::Unsigned(Some(8)),
    },
    Primitive {
        name: "u16",
        kind: PrimitiveKind::Unsigned(Some(16)),
    },
    Primitive {
        name: "u32",
        kind: PrimitiveKind::Unsigned(Some(32)),
    },
    Primitive {
        name: "u64",
        kind: PrimitiveKind::Unsigned(Some(64)),
    },
    Primitive {
        name: "u128",
        kind: PrimitiveKind::Unsigned(Some(128)),
    },
    Primitive {
        name: "usize",
        kind: PrimitiveKind::Unsigned(None),
    },
    Primitive {
        name: "i8",
        kind: PrimitiveKind::Signed(Some(8)),
    },
    Primitive {
        name: "i16",
        kind: PrimitiveKind::Signed(Some(16)),
    },
    Primitive {
        name: "i32",
        kind: PrimitiveKind::Signed(Some(32)),
    },
    Primitive {
        name: "i64",
        kind: PrimitiveKind::Signed(Some(64)),
    },
    Primitive {
        name: "i128",
        kind: PrimitiveKind::Signed(Some(128)),
    },
    Primitive {
        name: "isize",
        kind: PrimitiveKind::Signed(None),
    },
];

impl Primitive {
    fn ty(&self) -> Ident {
        format_ident!("{}", self.name)
    }

    /// The largest non-negative value the primitive can hold, when known at
    /// macro-expansion time.
    fn max_value(&self) -> Option<u128> {
        match self.kind {
            PrimitiveKind::Unsigned(Some(bits)) => Some(max_unsigned(bits)),
            PrimitiveKind::Signed(Some(bits)) => Some(max_signed(bits)),
            PrimitiveKind::Unsigned(None) | PrimitiveKind::Signed(None) => None,
        }
    }

    /// The largest residue a primitive value can map to modulo `modulus`.
    fn residue_bound(&self, modulus: u128) -> u128 {
        let modulus_bound = modulus - 1;
        match self.kind {
            PrimitiveKind::Unsigned(Some(_)) => self
                .max_value()
                .map_or(modulus_bound, |max| max.min(modulus_bound)),
            PrimitiveKind::Unsigned(None) | PrimitiveKind::Signed(_) => modulus_bound,
        }
    }

    /// A compile-time upper bound for the primitive's value range.
    ///
    /// `usize` and `isize` are assumed to be at most 64 bits wide, which holds
    /// for every supported target. A wider bound can only make the
    /// compile-time quotient range check more conservative.
    fn bound_max(&self) -> u128 {
        match self.kind {
            PrimitiveKind::Unsigned(Some(bits)) => max_unsigned(bits),
            PrimitiveKind::Unsigned(None) => u64::MAX as u128,
            PrimitiveKind::Signed(Some(bits)) => max_signed(bits),
            PrimitiveKind::Signed(None) => i64::MAX as u128,
        }
    }

    /// A compile-time lower bound for a signed primitive's value range.
    ///
    /// Unsigned primitives return `0`. `isize` uses the conservative `i64`
    /// bound.
    fn bound_min(&self) -> i128 {
        match self.kind {
            PrimitiveKind::Unsigned(_) => 0,
            PrimitiveKind::Signed(Some(bits)) => min_signed(bits),
            PrimitiveKind::Signed(None) => i64::MIN as i128,
        }
    }

    fn bits(&self) -> Option<u32> {
        match self.kind {
            PrimitiveKind::Unsigned(bits) | PrimitiveKind::Signed(bits) => bits,
        }
    }
}

fn reduction_name(primitive: &Primitive) -> Ident {
    format_ident!("__cyclique_reduce_{}", primitive.name)
}

/// Whether combining the reduction with the operation itself is worthwhile.
///
/// Widening the operands to the next integer type makes the operation a single
/// modulo. This pays off for 8- and 16-bit representations, where the wider
/// modulo is cheap; larger widths are better served by reducing the primitive
/// first.
fn combined_reduction_worthwhile(repr: ReprType, primitive: &Primitive) -> bool {
    repr.bits() <= 16 && primitive.bits().is_some_and(|bits| bits <= repr.bits())
}

fn next_signed_type(repr: ReprType) -> Option<&'static str> {
    match repr {
        ReprType::U8 => Some("i16"),
        ReprType::U16 => Some("i32"),
        ReprType::U32 | ReprType::U64 | ReprType::U128 => None,
    }
}

fn small_unsigned(bits: u32) -> Option<&'static str> {
    match bits {
        0..=8 => Some("u8"),
        9..=16 => Some("u16"),
        17..=32 => Some("u32"),
        33..=64 => Some("u64"),
        65..=128 => Some("u128"),
        _ => None,
    }
}

fn small_signed(bits: u32) -> Option<&'static str> {
    match bits {
        0..=8 => Some("i8"),
        9..=16 => Some("i16"),
        17..=32 => Some("i32"),
        33..=64 => Some("i64"),
        65..=128 => Some("i128"),
        _ => None,
    }
}

fn value_bits(class: Class) -> u32 {
    match class {
        Class::Zst => 0,
        Class::Boundary(repr) => repr.bits(),
        Class::NonBoundary { modulus, .. } => 128 - modulus.leading_zeros(),
    }
}

fn max_unsigned(bits: u32) -> u128 {
    if bits == 128 {
        u128::MAX
    } else {
        (1u128 << bits) - 1
    }
}

fn max_signed(bits: u32) -> u128 {
    (1u128 << (bits - 1)) - 1
}

fn min_signed(bits: u32) -> i128 {
    if bits == 128 {
        i128::MIN
    } else {
        -(1i128 << (bits - 1))
    }
}

/// The three families of modulus types.
#[derive(Clone, Copy)]
enum Class {
    /// Exactly one value, represented without storage.
    Zst,
    /// The modulus covers the whole representation type, so every value of the
    /// representation is valid and wrapping arithmetic is modular arithmetic.
    Boundary(ReprType),
    /// The modulus is strictly smaller than the representation's capacity.
    NonBoundary {
        repr: ReprType,
        modulus: u128,
        power_of_two: bool,
    },
}

impl Class {
    fn of(divisor: Divisor) -> Self {
        match divisor.repr_type() {
            ReprTypeOrZst::Zst => Self::Zst,
            ReprTypeOrZst::NonZero(repr) => {
                if divisor.is_boundary() {
                    Self::Boundary(repr)
                } else {
                    let modulus = divisor.count();
                    Self::NonBoundary {
                        repr,
                        modulus,
                        power_of_two: divisor.is_power_of_two(),
                    }
                }
            }
        }
    }
}

pub fn expand_new_unchecked_impl(
    tokens: &mut pm2::TokenStream,
    type_name: &Ident,
    count: crate::repr::NonBoundaryDivisor,
) {
    let mem = mem_path();
    let repr_type = count.repr_type();
    let count = count.count();
    let valid_range_src = format!("`0..{count}`");
    tokens.extend(quote! {
        const impl #type_name {
            /// Creates a new value directly from its raw representation without checking whether the
            /// value falls in the
            #[doc = #valid_range_src]
            /// range.
            ///
            /// # Safety
            /// Caller must ensure that value falls in the
            #[doc = #valid_range_src]
            /// range. Otherwise it is undefined behavior.
            #[inline(always)]
            pub unsafe fn new_unchecked(value: #repr_type) -> Self {
                unsafe { #mem::transmute(value) }
            }
        }
    });
}

pub fn expand_ops_impls(
    tokens: &mut pm2::TokenStream,
    type_name: &Ident,
    divisor: Divisor,
    config: crate::ModulusConfig,
) {
    let class = Class::of(divisor);
    if let ReprTypeOrZst::NonZero(repr) = divisor.repr_type() {
        expand_deref(tokens, type_name, repr);
    }
    expand_modulus_type(tokens, type_name, class);
    expand_divisor_as_impl(tokens, type_name, class);
    expand_modulus_float_impl(tokens, type_name, class);

    if matches!(class, Class::Zst) {
        expand_zst_deref(tokens, type_name);
    }

    match class {
        Class::Zst => expand_zst_ops(tokens, type_name, config),
        Class::Boundary(repr) => expand_boundary_ops(tokens, type_name, repr, config),
        Class::NonBoundary {
            repr,
            modulus,
            power_of_two,
        } => expand_non_boundary_ops(tokens, type_name, repr, modulus, power_of_two, config),
    }

    expand_quotient_methods(tokens, type_name, class, config);
    expand_overflowing_methods(tokens, type_name, class, config);
    expand_iterator_impls(tokens, type_name, config);

    expand_nonzero_repr_impl(tokens, type_name, class);
    expand_modulus_arithmetic_impl(tokens, type_name, class);
    let is_prime = divisor.is_prime();
    expand_nonzero_mixed_impl(tokens, type_name, is_prime);
    expand_nonzero_mul_impl(tokens, type_name, class, is_prime);

    if config.inverse {
        expand_inverse_impl(tokens, type_name, class);
    }

    if is_prime {
        expand_prime_modulus_impl(tokens, type_name, class);
    }
}

fn expand_deref(tokens: &mut pm2::TokenStream, type_name: &Ident, repr: ReprType) {
    let mem = mem_path();
    tokens.extend(quote! {
        const impl ::cyclique::__private::core::ops::Deref for #type_name {
            type Target = #repr;
            #[inline(always)]
            fn deref(&self) -> &Self::Target {
                // SAFETY: the modulus type has the same memory layout as its
                // representation type
                unsafe { #mem::transmute(self) }
            }
        }
    });
}

fn expand_zst_deref(tokens: &mut pm2::TokenStream, type_name: &Ident) {
    tokens.extend(quote! {
        const impl ::cyclique::__private::core::ops::Deref for #type_name {
            type Target = ();

            #[inline(always)]
            fn deref(&self) -> &Self::Target {
                &()
            }
        }
    });
}

fn expand_modulus_type(tokens: &mut pm2::TokenStream, type_name: &Ident, class: Class) {
    let num = num_path();
    let pat = pat_path();

    let (repr, nonzero_repr, divisor) = match class {
        // For boundary moduli the representation wraps around, and zero
        // encodes the fact that the divisor is `2^bits`.
        Class::Boundary(repr) => {
            let divisor = repr_literal(repr, 0);
            (
                quote!(#repr),
                quote!(#num::NonZero<#repr>),
                quote!(#divisor),
            )
        }
        Class::NonBoundary { repr, modulus, .. } => {
            let divisor = repr_literal(repr, modulus);
            let modulus = Literal::u128_unsuffixed(modulus);
            (
                quote!(#repr),
                quote!(#pat::pattern_type!(#repr is 1..#modulus)),
                quote!(#divisor),
            )
        }
        Class::Zst => (quote!(()), quote!(!), quote!(())),
    };
    tokens.extend(quote! {
        const impl ::cyclique::ModulusType for #type_name {
            type Repr = #repr;
            #[doc(hidden)]
            type __NonZeroInner = #nonzero_repr;
            const DIVISOR: #repr = #divisor;
        }
    });
}

fn expand_divisor_as_impl(tokens: &mut pm2::TokenStream, type_name: &Ident, class: Class) {
    let modulus = match class {
        Class::Zst => Some(1u128),
        Class::Boundary(repr) => {
            if repr.bits() < 128 {
                Some(1u128 << repr.bits())
            } else {
                None
            }
        }
        Class::NonBoundary { modulus, .. } => Some(modulus),
    };
    let Some(modulus) = modulus else {
        return;
    };

    let value = Literal::u128_unsuffixed(modulus);
    for (target, max) in [
        ("u8", u8::MAX as u128),
        ("u16", u16::MAX as u128),
        ("u32", u32::MAX as u128),
        ("u64", u64::MAX as u128),
        ("u128", u128::MAX),
        ("i8", i8::MAX as u128),
        ("i16", i16::MAX as u128),
        ("i32", i32::MAX as u128),
        ("i64", i64::MAX as u128),
        ("i128", i128::MAX as u128),
    ] {
        if modulus <= max {
            let target = format_ident!("{}", target);
            tokens.extend(quote! {
                const impl ::cyclique::DivisorAs<#target> for #type_name {
                    #[inline(always)]
                    fn __divisor() -> #target {
                        #value as #target
                    }
                }
            });
        }
    }

    for (target, max) in [("f32", 1u128 << 24), ("f64", 1u128 << 53)] {
        if modulus <= max {
            let target = format_ident!("{}", target);
            tokens.extend(quote! {
                const impl ::cyclique::DivisorAs<#target> for #type_name {
                    #[inline(always)]
                    fn __divisor() -> #target {
                        #value as #target
                    }
                }
            });
        }
    }

    for (target, max) in [("usize", u64::MAX as u128), ("isize", i64::MAX as u128)] {
        let target = format_ident!("{}", target);
        for (width, limit) in [
            (16u32, u16::MAX as u128),
            (32, u32::MAX as u128),
            (64, u64::MAX as u128),
        ] {
            let limit = if target == "isize" {
                match width {
                    16 => i16::MAX as u128,
                    32 => i32::MAX as u128,
                    _ => i64::MAX as u128,
                }
            } else {
                limit
            };
            if modulus <= max && modulus <= limit {
                let width = Literal::string(&width.to_string());
                tokens.extend(quote! {
                    #[cfg(target_pointer_width = #width)]
                    const impl ::cyclique::DivisorAs<#target> for #type_name {
                        #[inline(always)]
                        fn __divisor() -> #target {
                            #value as #target
                        }
                    }
                });
            }
        }
    }
}

fn expand_modulus_float_impl(tokens: &mut pm2::TokenStream, type_name: &Ident, class: Class) {
    let modulus = match class {
        Class::Zst => 1u128,
        Class::Boundary(repr) => {
            if repr.bits() < 128 {
                1u128 << repr.bits()
            } else {
                return;
            }
        }
        Class::NonBoundary { modulus, .. } => modulus,
    };

    for (float, max) in [("f32", 1u128 << 24), ("f64", 1u128 << 53)] {
        if modulus > max {
            continue;
        }

        let float = format_ident!("{}", float);
        let value = Literal::u128_unsuffixed(modulus);

        if let Class::Zst = class {
            tokens.extend(quote! {
                const impl ::cyclique::ModulusFromFloat<#float> for #type_name {
                    #[inline(always)]
                    fn from_float<M: const ::cyclique::rounding::RoundMode<#float>>(
                        _value: #float,
                    ) -> Self {
                        Self::default()
                    }

                    #[inline(always)]
                    fn from_ratio<M: const ::cyclique::rounding::RoundMode<#float>>(
                        _ratio: #float,
                    ) -> Self {
                        Self::default()
                    }
                }
            });
            continue;
        }

        let conversion = match class {
            Class::Boundary(repr) => quote!(Self::new(reduced as #repr)),
            Class::NonBoundary { repr, .. } => quote! {
                // SAFETY: `reduced` is in `0..modulus`, so the cast is a valid residue.
                unsafe { Self::new_unchecked(reduced as #repr) }
            },
            Class::Zst => unreachable!(),
        };

        tokens.extend(quote! {
            const impl ::cyclique::ModulusFromFloat<#float> for #type_name {
                #[inline(always)]
                fn from_float<M: const ::cyclique::rounding::RoundMode<#float>>(
                    value: #float,
                ) -> Self {
                    let rounded = <M as ::cyclique::rounding::RoundMode<#float>>::round(value);
                    let reduced = ::cyclique::__private::reduce_mod_f64(
                        rounded as f64,
                        #value as f64,
                    );
                    #conversion
                }

                #[inline(always)]
                fn from_ratio<M: const ::cyclique::rounding::RoundMode<#float>>(
                    ratio: #float,
                ) -> Self {
                    let scaled = ratio * (#value as #float);
                    let rounded = <M as ::cyclique::rounding::RoundMode<#float>>::round(
                        scaled,
                    );
                    let reduced = ::cyclique::__private::reduce_mod_f64(
                        rounded as f64,
                        #value as f64,
                    );
                    #conversion
                }
            }
        });
    }
}

/// The actual modulus used to derive quotient bounds.
///
/// A zero value encodes `2^128`, mirroring `ModulusType::DIVISOR`.
#[derive(Clone, Copy)]
struct ModulusBound(u128);

impl ModulusBound {
    /// Smallest integer greater than or equal to `value / self`.
    fn ceil_div(self, value: u128) -> u128 {
        if self.0 == 0 {
            u128::from(value != 0)
        } else {
            value.div_ceil(self.0)
        }
    }

    /// Floor division of a signed value by the modulus.
    fn floor_div_signed(self, value: i128) -> i128 {
        if self.0 == 0 || self.0 > i128::MAX as u128 {
            if value < 0 { -1 } else { 0 }
        } else {
            value.div_euclid(self.0 as i128)
        }
    }

    /// Non-negative remainder of a signed value modulo the modulus.
    fn floor_rem_signed(self, value: i128) -> u128 {
        if self.0 == 0 {
            value as u128
        } else if self.0 > i128::MAX as u128 {
            if value < 0 {
                self.0 - value.unsigned_abs()
            } else {
                value as u128
            }
        } else {
            value.rem_euclid(self.0 as i128) as u128
        }
    }
}

/// The inclusive quotient range one operation can produce for a fixed modulus
/// class and `rhs` type.
#[derive(Clone, Copy)]
struct QuotientRange {
    min: i128,
    max: u128,
    /// Magnitude of the true minimum when it is smaller than `i128::MIN`.
    below_i128: Option<u128>,
}

impl QuotientRange {
    const fn new(min: i128, max: u128) -> Self {
        Self {
            min,
            max,
            below_i128: None,
        }
    }

    fn add(primitive: Primitive, modulus: ModulusBound) -> Self {
        let max = modulus.ceil_div(primitive.bound_max());
        match primitive.kind {
            PrimitiveKind::Unsigned(_) => Self::new(0, max),
            PrimitiveKind::Signed(_) => {
                Self::new(modulus.floor_div_signed(primitive.bound_min()), max)
            }
        }
    }

    fn sub(primitive: Primitive, modulus: ModulusBound) -> Self {
        match primitive.kind {
            PrimitiveKind::Unsigned(_) => {
                let magnitude = modulus.ceil_div(primitive.bound_max());
                if magnitude > 1u128 << 127 {
                    // No primitive quotient type can represent this minimum.
                    Self {
                        min: i128::MIN,
                        max: 0,
                        below_i128: Some(magnitude),
                    }
                } else {
                    Self::new((magnitude as i128).wrapping_neg(), 0)
                }
            }
            PrimitiveKind::Signed(_) => {
                let magnitude = modulus.ceil_div(primitive.bound_max());
                let high = modulus.floor_div_signed(primitive.bound_max() as i128);
                Self::new((magnitude as i128).wrapping_neg(), high as u128 + 1)
            }
        }
    }

    fn mul(primitive: Primitive, modulus: ModulusBound) -> Self {
        let high = primitive.bound_max() - modulus.ceil_div(primitive.bound_max());
        match primitive.kind {
            PrimitiveKind::Unsigned(_) => Self::new(0, high),
            PrimitiveKind::Signed(_) => {
                let low = primitive.bound_min();
                let quotient = modulus.floor_div_signed(low);
                let remainder = modulus.floor_rem_signed(low);
                Self::new(low - quotient - i128::from(remainder != 0), high)
            }
        }
    }

    /// Emits the compile-time assertion that rejects an unsuitable `Q`.
    fn assertion(self) -> pm2::TokenStream {
        let min = Literal::i128_suffixed(self.min);
        let max = Literal::u128_suffixed(self.max);
        if let Some(magnitude) = self.below_i128 {
            let magnitude = Literal::u128_suffixed(magnitude);
            // The magnitude exceeds `i128::MIN.unsigned_abs()`, so the extra
            // condition fails for every primitive quotient type.
            return quote! {
                const {
                    assert!(
                        Q::MIN <= #min
                            && Q::MAX >= #max
                            && Q::MIN.unsigned_abs() >= #magnitude
                    );
                }
            };
        }
        quote! {
            const { assert!(Q::MIN <= #min && Q::MAX >= #max); }
        }
    }
}

fn expand_quotient_impl(
    tokens: &mut pm2::TokenStream,
    type_name: &Ident,
    trait_name: &Ident,
    method_name: &Ident,
    rhs: pm2::TokenStream,
    range: QuotientRange,
    body: pm2::TokenStream,
) {
    let assertion = range.assertion();
    tokens.extend(quote! {
        const impl<Q> ::cyclique::ops::#trait_name<#rhs, Q> for #type_name
        where
            Q: const ::cyclique::ops::Quotient,
        {
            type Remainder = Self;
            #[inline(always)]
            fn #method_name(self, rhs: #rhs) -> (Q, Self::Remainder) {
                #assertion
                let (remainder, quotient) = { #body };
                (quotient, remainder)
            }
        }
    });
}

fn primitive_add_body(class: Class, n: &Literal, primitive: Primitive) -> pm2::TokenStream {
    if matches!(class, Class::Zst) {
        return match primitive.kind {
            PrimitiveKind::Unsigned(_) => quote! {
                (self + rhs, Q::from_u128(rhs as u128))
            },
            PrimitiveKind::Signed(_) => quote! {
                (self + rhs, Q::from_i128(rhs as i128))
            },
        };
    }

    match primitive.kind {
        PrimitiveKind::Unsigned(_) => {
            let bits = primitive.bits().map(|bits| value_bits(class).max(bits) + 1);
            if let Some(ty) = bits.and_then(small_unsigned) {
                let ty = format_ident!("{}", ty);
                return quote! {
                    let quotient = ((*self as #ty + rhs as #ty) / (#n as #ty)) as u128;
                    (self + rhs, Q::from_u128(quotient))
                };
            }
            quote! {
                let quotient = ::cyclique::__private::add_quotient_u128(
                    *self as u128,
                    rhs as u128,
                    #n,
                );
                (self + rhs, Q::from_u128(quotient))
            }
        }
        PrimitiveKind::Signed(_) => {
            let bits = primitive.bits().map(|bits| value_bits(class).max(bits) + 1);
            if let Some(ty) = bits.and_then(small_signed) {
                let ty = format_ident!("{}", ty);
                return quote! {
                    let quotient = ((*self as #ty + rhs as #ty).div_euclid(#n as #ty)) as i128;
                    (self + rhs, Q::from_i128(quotient))
                };
            }
            quote! {
                let quotient = ::cyclique::__private::add_quotient_i128(
                    *self as u128,
                    rhs as i128,
                    #n,
                );
                (self + rhs, Q::from_i128(quotient))
            }
        }
    }
}

fn primitive_sub_body(class: Class, n: &Literal, primitive: Primitive) -> pm2::TokenStream {
    if matches!(class, Class::Zst) {
        return match primitive.kind {
            PrimitiveKind::Unsigned(_) => quote! {
                (
                    self - rhs,
                    Q::from_i128((rhs as i128).wrapping_neg()),
                )
            },
            PrimitiveKind::Signed(_) => quote! {
                (
                    self - rhs,
                    if rhs < 0 {
                        Q::from_u128(rhs.unsigned_abs() as u128)
                    } else {
                        Q::from_i128(-(rhs as i128))
                    },
                )
            },
        };
    }

    let bits = primitive.bits().map(|bits| value_bits(class).max(bits) + 1);
    if let Some(ty) = bits.and_then(small_signed) {
        let ty = format_ident!("{}", ty);
        return quote! {
            let quotient = ((*self as #ty - rhs as #ty).div_euclid(#n as #ty)) as i128;
            (self - rhs, Q::from_i128(quotient))
        };
    }
    match primitive.kind {
        PrimitiveKind::Unsigned(_) => quote! {
            let quotient = ::cyclique::__private::sub_quotient_u128(
                *self as u128,
                rhs as u128,
                #n,
            );
            (self - rhs, Q::from_i128(quotient))
        },
        PrimitiveKind::Signed(_) => quote! {
            let quotient = ::cyclique::__private::sub_quotient_i128(
                *self as u128,
                rhs as i128,
                #n,
            );
            (self - rhs, Q::from_i128(quotient))
        },
    }
}

fn primitive_mul_body(class: Class, n: &Literal, primitive: Primitive) -> pm2::TokenStream {
    if matches!(class, Class::Zst) {
        return quote! {
            (self * rhs, Q::from_u128(0u128))
        };
    }

    match primitive.kind {
        PrimitiveKind::Unsigned(_) => {
            let bits = primitive.bits().map(|bits| value_bits(class) + bits);
            if let Some(ty) = bits.and_then(small_unsigned) {
                let ty = format_ident!("{}", ty);
                return quote! {
                    let quotient = ((*self as #ty * rhs as #ty) / (#n as #ty)) as u128;
                    (self * rhs, Q::from_u128(quotient))
                };
            }
            quote! {
                let quotient = ::cyclique::__private::mul_quotient_u128(
                    *self as u128,
                    rhs as u128,
                    #n,
                );
                (self * rhs, Q::from_u128(quotient))
            }
        }
        PrimitiveKind::Signed(_) => {
            let bits = primitive.bits().map(|bits| value_bits(class) + bits + 1);
            if let Some(ty) = bits.and_then(small_signed) {
                let ty = format_ident!("{}", ty);
                return quote! {
                    let quotient = ((*self as #ty * rhs as #ty).div_euclid(#n as #ty)) as i128;
                    (self * rhs, Q::from_i128(quotient))
                };
            }
            quote! {
                let quotient = ::cyclique::__private::mul_quotient_i128(
                    *self as u128,
                    rhs as i128,
                    #n,
                );
                (self * rhs, Q::from_i128(quotient))
            }
        }
    }
}

fn expand_quotient_methods(
    tokens: &mut pm2::TokenStream,
    type_name: &Ident,
    class: Class,
    config: crate::ModulusConfig,
) {
    let add_min = 0i128;
    let mut add_max = 1u128;
    let mut sub_min = -1i128;
    let sub_max = 0u128;
    let mul_max = match class {
        Class::Zst => 0,
        Class::Boundary(repr) if repr.bits() == 128 => u128::MAX - 1,
        Class::Boundary(repr) => (1u128 << repr.bits()) - 2,
        Class::NonBoundary { modulus, .. } => modulus.saturating_sub(2),
    };

    if matches!(class, Class::Zst) {
        add_max = 0;
        sub_min = 0;
    }

    let n = match class {
        Class::Zst => 1,
        Class::Boundary(repr) if repr.bits() < 128 => 1u128 << repr.bits(),
        Class::Boundary(_) => 0,
        Class::NonBoundary { modulus, .. } => modulus,
    };
    let n_literal = Literal::u128_suffixed(n);
    let modulus = ModulusBound(n);

    let add_quotient = match class {
        Class::Zst => quote!(0u128),
        Class::Boundary(_) => quote! {
            (*self).overflowing_add(*rhs).1 as u128
        },
        Class::NonBoundary { .. } => {
            let bits = value_bits(class) + 1;
            if let Some(ty) = small_unsigned(bits) {
                let ty = format_ident!("{}", ty);
                quote! {
                    ((*self as #ty + *rhs as #ty) / (#n_literal as #ty)) as u128
                }
            } else {
                quote! {
                    let (sum, carry) = (*self).overflowing_add(*rhs);
                    (carry || sum >= #n_literal) as u128
                }
            }
        }
    };

    let mul_quotient = match class {
        Class::Zst => quote!(0u128),
        Class::Boundary(ReprType::U128) => quote! {
            ::cyclique::__private::wide_mul(*self, *rhs).1
        },
        Class::Boundary(repr) => {
            let bits = repr.bits();
            if let Some(ty) = small_unsigned(bits * 2) {
                let ty = format_ident!("{}", ty);
                quote! {
                    ((*self as #ty * *rhs as #ty) >> #bits) as u128
                }
            } else {
                quote! {
                    ::cyclique::__private::wide_mul(*self, *rhs).1
                }
            }
        }
        Class::NonBoundary { .. } => {
            let bits = value_bits(class) * 2;
            if let Some(ty) = small_unsigned(bits) {
                let ty = format_ident!("{}", ty);
                quote! {
                    ((*self as #ty * *rhs as #ty) / (#n_literal as #ty)) as u128
                }
            } else {
                quote! {
                    let (low, high) = ::cyclique::__private::wide_mul(*self, *rhs);
                    ::cyclique::__private::div_rem_u256(high, low, #n_literal).0
                }
            }
        }
    };

    if config.add_self {
        let self_body = if matches!(class, Class::Zst) {
            quote! {
                (self, Q::from_u128(0u128))
            }
        } else {
            quote! {
                let quotient = { #add_quotient };
                (self + rhs, Q::from_u128(quotient))
            }
        };
        expand_quotient_impl(
            tokens,
            type_name,
            &format_ident!("AddWithQuotient"),
            &format_ident!("add_with_quotient"),
            quote!(Self),
            QuotientRange::new(add_min, add_max),
            self_body,
        );
        tokens.extend(quote! {
            const impl #type_name {
                /// Adds `rhs` to this residue and returns the quotient discarded
                /// by the modular reduction followed by the resulting residue.
                ///
                /// `rhs` may be another value of this modulus type or a
                /// primitive integer. `Q` must be able to represent the
                /// quotient range of the operation; a type that is too narrow
                /// is rejected at compile time.
                #[inline(always)]
                pub fn add_with_quotient<Q, Rhs>(self, rhs: Rhs) -> (Q, Self)
                where
                    Q: const ::cyclique::ops::Quotient,
                    Self: const ::cyclique::ops::AddWithQuotient<Rhs, Q, Remainder = Self>,
                {
                    <Self as ::cyclique::ops::AddWithQuotient<Rhs, Q>>::add_with_quotient(
                        self, rhs,
                    )
                }
            }
        });
    }

    if config.add_self {
        let sub_body = if matches!(class, Class::Zst) {
            quote! {
                (self, Q::from_u128(0u128))
            }
        } else {
            quote! {
                let quotient = if *self < *rhs { -1i128 } else { 0i128 };
                (self - rhs, Q::from_i128(quotient))
            }
        };
        expand_quotient_impl(
            tokens,
            type_name,
            &format_ident!("SubWithQuotient"),
            &format_ident!("sub_with_quotient"),
            quote!(Self),
            QuotientRange::new(sub_min, sub_max),
            sub_body,
        );
        tokens.extend(quote! {
            const impl #type_name {
                /// Subtracts `rhs` from this residue and returns the signed quotient
                /// discarded by the modular reduction followed by the resulting residue.
                ///
                /// `rhs` may be another value of this modulus type or a primitive
                /// integer. `Q` must be able to represent the quotient range of the
                /// operation; a type that is too narrow is rejected at compile time.
                #[inline(always)]
                pub fn sub_with_quotient<Q, Rhs>(self, rhs: Rhs) -> (Q, Self)
                where
                    Q: const ::cyclique::ops::Quotient,
                    Self: const ::cyclique::ops::SubWithQuotient<Rhs, Q, Remainder = Self>,
                {
                    <Self as ::cyclique::ops::SubWithQuotient<Rhs, Q>>::sub_with_quotient(
                        self, rhs,
                    )
                }
            }
        });
    }

    if config.mul_self {
        let self_body = if matches!(class, Class::Zst) {
            quote! {
                (self, Q::from_u128(0u128))
            }
        } else {
            quote! {
                let quotient = { #mul_quotient };
                (self * rhs, Q::from_u128(quotient))
            }
        };
        expand_quotient_impl(
            tokens,
            type_name,
            &format_ident!("MulWithQuotient"),
            &format_ident!("mul_with_quotient"),
            quote!(Self),
            QuotientRange::new(0, mul_max),
            self_body,
        );
    }

        tokens.extend(quote! {
            const impl #type_name {
                /// Multiplies this residue by `rhs` and returns the quotient
                /// discarded by the modular reduction followed by the resulting residue.
                ///
                /// `rhs` may be another value of this modulus type or a primitive
                /// integer. `Q` must be able to represent the quotient range of
                /// the operation; a type that is too narrow is rejected at
                /// compile time.
                #[inline(always)]
                pub fn mul_with_quotient<Q, Rhs>(self, rhs: Rhs) -> (Q, Self)
                where
                    Q: const ::cyclique::ops::Quotient,
                    Self: const ::cyclique::ops::MulWithQuotient<Rhs, Q, Remainder = Self>,
                {
                    <Self as ::cyclique::ops::MulWithQuotient<Rhs, Q>>::mul_with_quotient(
                        self, rhs,
                    )
                }
            }
        });

    for primitive in PRIMITIVES {
        let ty = primitive.ty();
        let rhs = quote!(#ty);
        if config.add_self {
            expand_quotient_impl(
                tokens,
                type_name,
                &format_ident!("AddWithQuotient"),
                &format_ident!("add_with_quotient"),
                rhs.clone(),
                QuotientRange::add(primitive, modulus),
                primitive_add_body(class, &n_literal, primitive),
            );
        }
        expand_quotient_impl(
            tokens,
            type_name,
            &format_ident!("SubWithQuotient"),
            &format_ident!("sub_with_quotient"),
            rhs.clone(),
            QuotientRange::sub(primitive, modulus),
            primitive_sub_body(class, &n_literal, primitive),
        );
        expand_quotient_impl(
            tokens,
            type_name,
            &format_ident!("MulWithQuotient"),
            &format_ident!("mul_with_quotient"),
            rhs,
            QuotientRange::mul(primitive, modulus),
            primitive_mul_body(class, &n_literal, primitive),
        );
    }
}

fn same_width_signed(repr: ReprType) -> &'static str {
    match repr {
        ReprType::U8 => "i8",
        ReprType::U16 => "i16",
        ReprType::U32 => "i32",
        ReprType::U64 => "i64",
        ReprType::U128 => "i128",
    }
}

fn expand_overflowing_methods(
    tokens: &mut pm2::TokenStream,
    type_name: &Ident,
    class: Class,
    config: crate::ModulusConfig,
) {
    if !config.add_self {
        return;
    }
    if config.add_self {
        let body = match class {
            Class::Zst => quote! { (self, false) },
            Class::Boundary(_) => quote! {
                let (value, overflow) = (*self).overflowing_add(*rhs);
                (Self::new(value), overflow)
            },
            Class::NonBoundary {
                repr,
                modulus,
                power_of_two: _,
            } => {
                let n = repr_literal(repr, modulus);
                if modulus <= (1u128 << (repr.bits() - 1)) {
                    quote! {
                        let sum = *self + *rhs;
                        let overflow = sum >= #n;
                        let value = if overflow { sum - #n } else { sum };
                        // SAFETY: `value` is the reduction of two residues, so it is `< modulus`.
                        (unsafe { Self::new_unchecked(value) }, overflow)
                    }
                } else {
                    quote! {
                        let (sum, carry) = (*self).overflowing_add(*rhs);
                        let (wrapped, borrow) = sum.overflowing_sub(#n);
                        let overflow = carry || sum >= #n;
                        let value = if carry || !borrow { wrapped } else { sum };
                        // SAFETY: `value` is the reduction of two residues, so it is `< modulus`.
                        (unsafe { Self::new_unchecked(value) }, overflow)
                    }
                }
            }
        };
        tokens.extend(quote! {
            const impl #type_name {
                /// Adds two residues, wrapping around the modulus.
                ///
                /// Returns `(result, overflowed)`, where `overflowed` is `true`
                /// when the unreduced sum reached or exceeded the modulus.
                #[inline(always)]
                pub fn overflowing_add(self, rhs: Self) -> (Self, bool) {
                    #body
                }
            }
        });
    }

    let sub_body = match class {
        Class::Zst => quote! { (self, false) },
        Class::Boundary(_) => quote! {
            let (value, overflow) = (*self).overflowing_sub(*rhs);
            (Self::new(value), overflow)
        },
        Class::NonBoundary {
            repr,
            modulus,
            power_of_two: _,
        } => {
            let n = repr_literal(repr, modulus);
            let signed = format_ident!("{}", same_width_signed(repr));
            let signed_max = (1u128 << (repr.bits() - 1)) - 1;
            if modulus <= signed_max {
                quote! {
                    let difference = *self as #signed - *rhs as #signed;
                    let overflow = difference < 0;
                    let value = if overflow {
                        difference + #n as #signed
                    } else {
                        difference
                    };
                    // SAFETY: `value` is the reduction of two residues, so it is `< modulus`.
                    (unsafe { Self::new_unchecked(value as #repr) }, overflow)
                }
            } else {
                quote! {
                    let (difference, overflow) = (*self).overflowing_sub(*rhs);
                    let value = if overflow {
                        difference.wrapping_add(#n)
                    } else {
                        difference
                    };
                    // SAFETY: `value` is the reduction of two residues, so it is `< modulus`.
                    (unsafe { Self::new_unchecked(value) }, overflow)
                }
            }
        }
    };
    tokens.extend(quote! {
        const impl #type_name {
            /// Subtracts two residues, wrapping around the modulus.
            ///
            /// Returns `(result, overflowed)`, where `overflowed` is `true`
            /// when the subtraction underflowed modulo the modulus.
            #[inline(always)]
            pub fn overflowing_sub(self, rhs: Self) -> (Self, bool) {
                #sub_body
            }
        }
    });
}

fn expand_iterator_impls(
    tokens: &mut pm2::TokenStream,
    type_name: &Ident,
    config: crate::ModulusConfig,
) {
    if config.add_self {
        tokens.extend(quote! {
            impl ::core::iter::Sum for #type_name {
                #[inline(always)]
                fn sum<I: ::core::iter::Iterator<Item = Self>>(iter: I) -> Self {
                    iter.fold(Self::from(0u8), |a, b| a + b)
                }
            }
        });
    }

    if config.mul_self {
        tokens.extend(quote! {
            impl ::core::iter::Product for #type_name {
                #[inline(always)]
                fn product<I: ::core::iter::Iterator<Item = Self>>(iter: I) -> Self {
                    iter.fold(Self::from(1u8), |a, b| a * b)
                }
            }
        });
    }
}

fn expand_zst_ops(tokens: &mut pm2::TokenStream, type_name: &Ident, config: crate::ModulusConfig) {
    let ops = ops_path();
    let num = num_path();

    if config.add_self {
        tokens.extend(quote! {
            const impl #ops::Add for #type_name {
                type Output = Self;
                #[inline(always)]
                fn add(self, _rhs: Self) -> Self { self }
            }

            const impl #ops::AddAssign for #type_name {
                #[inline(always)]
                fn add_assign(&mut self, _rhs: Self) {}
            }

            const impl #ops::Sub for #type_name {
                type Output = Self;
                #[inline(always)]
                fn sub(self, _rhs: Self) -> Self { self }
            }

            const impl #ops::SubAssign for #type_name {
                #[inline(always)]
                fn sub_assign(&mut self, _rhs: Self) {}
            }
        });
    }

    if config.mul_self {
        tokens.extend(quote! {
            const impl #ops::Mul for #type_name {
                type Output = Self;
                #[inline(always)]
                fn mul(self, _rhs: Self) -> Self { self }
            }

            const impl #ops::MulAssign for #type_name {
                #[inline(always)]
                fn mul_assign(&mut self, _rhs: Self) {}
            }
        });
    }

    tokens.extend(quote! {
        const impl #ops::Neg for #type_name {
            type Output = Self;
            #[inline(always)]
            fn neg(self) -> Self { self }
        }
    });

    for primitive in PRIMITIVES {
        let ty = primitive.ty();
        tokens.extend(quote! {
            const impl #ops::Add<#ty> for #type_name {
                type Output = Self;
                #[inline(always)]
                fn add(self, _rhs: #ty) -> Self { self }
            }

            const impl #ops::AddAssign<#ty> for #type_name {
                #[inline(always)]
                fn add_assign(&mut self, _rhs: #ty) {}
            }

            const impl #ops::Sub<#ty> for #type_name {
                type Output = Self;
                #[inline(always)]
                fn sub(self, _rhs: #ty) -> Self { self }
            }

            const impl #ops::SubAssign<#ty> for #type_name {
                #[inline(always)]
                fn sub_assign(&mut self, _rhs: #ty) {}
            }

            const impl #ops::Mul<#ty> for #type_name {
                type Output = Self;
                #[inline(always)]
                fn mul(self, _rhs: #ty) -> Self { self }
            }

            const impl #ops::MulAssign<#ty> for #type_name {
                #[inline(always)]
                fn mul_assign(&mut self, _rhs: #ty) {}
            }

            const impl ::cyclique::__private::core::convert::From<#ty> for #type_name {
                #[inline(always)]
                fn from(_value: #ty) -> Self { Self::default() }
            }

            const impl ::cyclique::__private::core::convert::From<#num::NonZero<#ty>> for #type_name {
                #[inline(always)]
                fn from(_value: #num::NonZero<#ty>) -> Self { Self::default() }
            }

            const impl #ops::Add<#num::NonZero<#ty>> for #type_name {
                type Output = Self;
                #[inline(always)]
                fn add(self, _rhs: #num::NonZero<#ty>) -> Self { self }
            }

            const impl #ops::Sub<#num::NonZero<#ty>> for #type_name {
                type Output = Self;
                #[inline(always)]
                fn sub(self, _rhs: #num::NonZero<#ty>) -> Self { self }
            }

            const impl #ops::Mul<#num::NonZero<#ty>> for #type_name {
                type Output = Self;
                #[inline(always)]
                fn mul(self, _rhs: #num::NonZero<#ty>) -> Self { self }
            }

            const impl #ops::AddAssign<#num::NonZero<#ty>> for #type_name {
                #[inline(always)]
                fn add_assign(&mut self, _rhs: #num::NonZero<#ty>) {}
            }

            const impl #ops::SubAssign<#num::NonZero<#ty>> for #type_name {
                #[inline(always)]
                fn sub_assign(&mut self, _rhs: #num::NonZero<#ty>) {}
            }

            const impl #ops::MulAssign<#num::NonZero<#ty>> for #type_name {
                #[inline(always)]
                fn mul_assign(&mut self, _rhs: #num::NonZero<#ty>) {}
            }
        });
    }
}

fn expand_boundary_ops(
    tokens: &mut pm2::TokenStream,
    type_name: &Ident,
    repr: ReprType,
    config: crate::ModulusConfig,
) {
    let ops = ops_path();
    let num = num_path();

    if config.add_self {
        tokens.extend(quote! {
            const impl #ops::Add for #type_name {
                type Output = Self;
                #[inline(always)]
                fn add(self, rhs: Self) -> Self {
                    Self::new((*self).wrapping_add(*rhs))
                }
            }

            const impl #ops::AddAssign for #type_name {
                #[inline(always)]
                fn add_assign(&mut self, rhs: Self) {
                    *self = *self + rhs;
                }
            }

            const impl #ops::Sub for #type_name {
                type Output = Self;
                #[inline(always)]
                fn sub(self, rhs: Self) -> Self {
                    Self::new((*self).wrapping_sub(*rhs))
                }
            }

            const impl #ops::SubAssign for #type_name {
                #[inline(always)]
                fn sub_assign(&mut self, rhs: Self) {
                    *self = *self - rhs;
                }
            }
        });
    }


    if config.mul_self {
        tokens.extend(quote! {
            const impl #ops::Mul for #type_name {
                type Output = Self;
                #[inline(always)]
                fn mul(self, rhs: Self) -> Self {
                    Self::new((*self).wrapping_mul(*rhs))
                }
            }

            const impl #ops::MulAssign for #type_name {
                #[inline(always)]
                fn mul_assign(&mut self, rhs: Self) {
                    *self = *self * rhs;
                }
            }
        });
    }

    tokens.extend(quote! {
        const impl #ops::Neg for #type_name {
            type Output = Self;
            #[inline(always)]
            fn neg(self) -> Self {
                Self::new((*self).wrapping_neg())
            }
        }
    });

    for primitive in PRIMITIVES {
        let ty = primitive.ty();
        tokens.extend(quote! {
            const impl #ops::Add<#ty> for #type_name {
                type Output = Self;
                #[inline(always)]
                fn add(self, rhs: #ty) -> Self {
                    Self::new((*self).wrapping_add(rhs as #repr))
                }
            }

            const impl #ops::AddAssign<#ty> for #type_name {
                #[inline(always)]
                fn add_assign(&mut self, rhs: #ty) {
                    *self = *self + rhs;
                }
            }

            const impl #ops::Sub<#ty> for #type_name {
                type Output = Self;
                #[inline(always)]
                fn sub(self, rhs: #ty) -> Self {
                    Self::new((*self).wrapping_sub(rhs as #repr))
                }
            }

            const impl #ops::SubAssign<#ty> for #type_name {
                #[inline(always)]
                fn sub_assign(&mut self, rhs: #ty) {
                    *self = *self - rhs;
                }
            }

            const impl #ops::Mul<#ty> for #type_name {
                type Output = Self;
                #[inline(always)]
                fn mul(self, rhs: #ty) -> Self {
                    Self::new((*self).wrapping_mul(rhs as #repr))
                }
            }

            const impl #ops::MulAssign<#ty> for #type_name {
                #[inline(always)]
                fn mul_assign(&mut self, rhs: #ty) {
                    *self = *self * rhs;
                }
            }

            const impl ::cyclique::__private::core::convert::From<#ty> for #type_name {
                #[inline(always)]
                fn from(value: #ty) -> Self {
                    Self::new(value as #repr)
                }
            }

            const impl ::cyclique::__private::core::convert::From<#num::NonZero<#ty>> for #type_name {
                #[inline(always)]
                fn from(value: #num::NonZero<#ty>) -> Self {
                    Self::new(value.get() as #repr)
                }
            }

            const impl #ops::Add<#num::NonZero<#ty>> for #type_name {
                type Output = Self;
                #[inline(always)]
                fn add(self, rhs: #num::NonZero<#ty>) -> Self {
                    Self::new((*self).wrapping_add(rhs.get() as #repr))
                }
            }

            const impl #ops::Sub<#num::NonZero<#ty>> for #type_name {
                type Output = Self;
                #[inline(always)]
                fn sub(self, rhs: #num::NonZero<#ty>) -> Self {
                    Self::new((*self).wrapping_sub(rhs.get() as #repr))
                }
            }

            const impl #ops::Mul<#num::NonZero<#ty>> for #type_name {
                type Output = Self;
                #[inline(always)]
                fn mul(self, rhs: #num::NonZero<#ty>) -> Self {
                    Self::new((*self).wrapping_mul(rhs.get() as #repr))
                }
            }

            const impl #ops::AddAssign<#num::NonZero<#ty>> for #type_name {
                #[inline(always)]
                fn add_assign(&mut self, rhs: #num::NonZero<#ty>) {
                    *self = *self + rhs;
                }
            }

            const impl #ops::SubAssign<#num::NonZero<#ty>> for #type_name {
                #[inline(always)]
                fn sub_assign(&mut self, rhs: #num::NonZero<#ty>) {
                    *self = *self - rhs;
                }
            }

            const impl #ops::MulAssign<#num::NonZero<#ty>> for #type_name {
                #[inline(always)]
                fn mul_assign(&mut self, rhs: #num::NonZero<#ty>) {
                    *self = *self * rhs;
                }
            }
        });
    }
}

fn expand_non_boundary_ops(
    tokens: &mut pm2::TokenStream,
    type_name: &Ident,
    repr: ReprType,
    modulus: u128,
    power_of_two: bool,
    config: crate::ModulusConfig,
) {
    let ops = ops_path();
    let num = num_path();

    let add_mod = add_mod_body(repr, modulus, power_of_two);
    let sub_mod = sub_mod_body(repr, modulus, power_of_two);
    let neg_mod = neg_mod_body(repr, modulus, power_of_two);
    let mul_mod = mul_mod_body(repr, modulus);
    let small_mul = (!power_of_two
        && PRIMITIVES.iter().any(|primitive| {
            !combined_reduction_worthwhile(repr, primitive)
                && product_fits(repr, modulus, primitive.residue_bound(modulus))
        }))
    .then(|| {
        let n = repr_literal(repr, modulus);
        quote! {
            /// Multiplies two residues whose product is known to fit in the
            /// representation type.
            #[doc(hidden)]
            #[inline(always)]
            fn __cyclique_mul_mod_small(a: #repr, b: #repr) -> #repr {
                a.wrapping_mul(b) % #n
            }
        }
    });
    let reductions = PRIMITIVES.iter().map(|primitive| {
        let name = reduction_name(primitive);
        let ty = primitive.ty();
        let reduction = reduce_expr(repr, modulus, power_of_two, *primitive, quote!(value));
        quote! {
            #[doc(hidden)]
            #[inline(always)]
            fn #name(value: #ty) -> #repr {
                #reduction
            }
        }
    });
    let n = repr_literal(repr, modulus);
    let primitive_ops = PRIMITIVES.iter().map(|primitive| {
        let add_name = format_ident!("__cyclique_add_primitive_{}", primitive.name);
        let mul_name = format_ident!("__cyclique_mul_primitive_{}", primitive.name);
        let ty = primitive.ty();
        let reduction = reduction_name(primitive);
        let wide = repr.next();
        let wide_signed = next_signed_type(repr).map(|wide| format_ident!("{}", wide));

        let add_body = if power_of_two {
            quote! { Self::__cyclique_add_mod(a, b as #repr) }
        } else if combined_reduction_worthwhile(repr, primitive) {
            match primitive.kind {
                PrimitiveKind::Unsigned(_) => {
                    if let Some(wide) = wide {
                        quote! { (((a as #wide) + (b as #wide)) % (#n as #wide)) as #repr }
                    } else {
                        quote! { Self::__cyclique_add_mod(a, Self::#reduction(b)) }
                    }
                }
                PrimitiveKind::Signed(_) => {
                    if let Some(wide) = wide_signed.clone() {
                        quote! {
                            (((a as #wide) + (b as #wide)).rem_euclid(#n as #wide)) as #repr
                        }
                    } else {
                        quote! { Self::__cyclique_add_mod(a, Self::#reduction(b)) }
                    }
                }
            }
        } else {
            quote! { Self::__cyclique_add_mod(a, Self::#reduction(b)) }
        };

        let mul_body = if power_of_two {
            quote! { Self::__cyclique_mul_mod(a, b as #repr) }
        } else if combined_reduction_worthwhile(repr, primitive) {
            match primitive.kind {
                PrimitiveKind::Unsigned(_) => {
                    if let Some(wide) = wide {
                        quote! { (((a as #wide) * (b as #wide)) % (#n as #wide)) as #repr }
                    } else {
                        mul_expr(
                            repr,
                            modulus,
                            power_of_two,
                            quote!(a),
                            quote!(Self::#reduction(b)),
                            primitive.residue_bound(modulus),
                        )
                    }
                }
                PrimitiveKind::Signed(_) => {
                    if let Some(wide) = wide_signed.clone() {
                        quote! {
                            (((a as #wide) * (b as #wide)).rem_euclid(#n as #wide)) as #repr
                        }
                    } else {
                        mul_expr(
                            repr,
                            modulus,
                            power_of_two,
                            quote!(a),
                            quote!(Self::#reduction(b)),
                            primitive.residue_bound(modulus),
                        )
                    }
                }
            }
        } else {
            mul_expr(
                repr,
                modulus,
                power_of_two,
                quote!(a),
                quote!(Self::#reduction(b)),
                primitive.residue_bound(modulus),
            )
        };

        quote! {
            #[doc(hidden)]
            #[inline(always)]
            fn #add_name(a: #repr, b: #ty) -> #repr {
                #add_body
            }

            #[doc(hidden)]
            #[inline(always)]
            fn #mul_name(a: #repr, b: #ty) -> #repr {
                #mul_body
            }
        }
    });

    tokens.extend(quote! {
        const impl #type_name {
            #[doc(hidden)]
            #[inline(always)]
            fn __cyclique_add_mod(a: #repr, b: #repr) -> #repr {
                #add_mod
            }

            #[doc(hidden)]
            #[inline(always)]
            fn __cyclique_sub_mod(a: #repr, b: #repr) -> #repr {
                #sub_mod
            }

            #[doc(hidden)]
            #[inline(always)]
            fn __cyclique_neg_mod(a: #repr) -> #repr {
                #neg_mod
            }

            #[doc(hidden)]
            #[inline(always)]
            fn __cyclique_mul_mod(a: #repr, b: #repr) -> #repr {
                #mul_mod
            }

            #small_mul
            #(#reductions)*
            #(#primitive_ops)*
        }
    });

    let add_body = quote! { unsafe { Self::new_unchecked(Self::__cyclique_add_mod(*self, *rhs)) } };
    let sub_body = quote! { unsafe { Self::new_unchecked(Self::__cyclique_sub_mod(*self, *rhs)) } };
    let mul_body = quote! { unsafe { Self::new_unchecked(Self::__cyclique_mul_mod(*self, *rhs)) } };
    let neg_body = quote! { unsafe { Self::new_unchecked(Self::__cyclique_neg_mod(*self)) } };

    if config.add_self {
        tokens.extend(quote! {
            const impl #ops::Add for #type_name {
                type Output = Self;
                #[inline(always)]
                fn add(self, rhs: Self) -> Self {
                    #add_body
                }
            }

            const impl #ops::AddAssign for #type_name {
                #[inline(always)]
                fn add_assign(&mut self, rhs: Self) {
                    *self = *self + rhs;
                }
            }

            const impl #ops::Sub for #type_name {
                type Output = Self;
                #[inline(always)]
                fn sub(self, rhs: Self) -> Self {
                    #sub_body
                }
            }

            const impl #ops::SubAssign for #type_name {
                #[inline(always)]
                fn sub_assign(&mut self, rhs: Self) {
                    *self = *self - rhs;
                }
            }
        });
    }


    if config.mul_self {
        tokens.extend(quote! {
            const impl #ops::Mul for #type_name {
                type Output = Self;
                #[inline(always)]
                fn mul(self, rhs: Self) -> Self {
                    #mul_body
                }
            }

            const impl #ops::MulAssign for #type_name {
                #[inline(always)]
                fn mul_assign(&mut self, rhs: Self) {
                    *self = *self * rhs;
                }
            }
        });
    }

    tokens.extend(quote! {
        const impl #ops::Neg for #type_name {
            type Output = Self;
            #[inline(always)]
            fn neg(self) -> Self {
                #neg_body
            }
        }
    });

    for primitive in PRIMITIVES {
        let ty = primitive.ty();
        let reduction = reduction_name(&primitive);
        let add_name = format_ident!("__cyclique_add_primitive_{}", primitive.name);
        let mul_name = format_ident!("__cyclique_mul_primitive_{}", primitive.name);

        let reduced = quote! { Self::#reduction(rhs) };
        let add_expr = quote! {
            unsafe { Self::new_unchecked(Self::#add_name(*self, rhs)) }
        };
        let sub_expr = quote! {
            unsafe { Self::new_unchecked(Self::__cyclique_sub_mod(*self, #reduced)) }
        };
        let product_expr = quote! {
            unsafe { Self::new_unchecked(Self::#mul_name(*self, rhs)) }
        };

        let from_expr = quote! { unsafe { Self::new_unchecked(Self::#reduction(value)) } };

        let nonzero_add = quote! {
            unsafe { Self::new_unchecked(Self::#add_name(*self, rhs.get())) }
        };
        let nonzero_sub = quote! {
            unsafe { Self::new_unchecked(Self::__cyclique_sub_mod(
                *self,
                Self::#reduction(rhs.get()),
            )) }
        };
        let nonzero_mul = quote! {
            unsafe { Self::new_unchecked(Self::#mul_name(*self, rhs.get())) }
        };

        tokens.extend(quote! {
            const impl #ops::Add<#ty> for #type_name {
                type Output = Self;
                #[inline(always)]
                fn add(self, rhs: #ty) -> Self {
                    #add_expr
                }
            }

            const impl #ops::AddAssign<#ty> for #type_name {
                #[inline(always)]
                fn add_assign(&mut self, rhs: #ty) {
                    *self = *self + rhs;
                }
            }

            const impl #ops::Sub<#ty> for #type_name {
                type Output = Self;
                #[inline(always)]
                fn sub(self, rhs: #ty) -> Self {
                    #sub_expr
                }
            }

            const impl #ops::SubAssign<#ty> for #type_name {
                #[inline(always)]
                fn sub_assign(&mut self, rhs: #ty) {
                    *self = *self - rhs;
                }
            }

            const impl #ops::Mul<#ty> for #type_name {
                type Output = Self;
                #[inline(always)]
                fn mul(self, rhs: #ty) -> Self {
                    #product_expr
                }
            }

            const impl #ops::MulAssign<#ty> for #type_name {
                #[inline(always)]
                fn mul_assign(&mut self, rhs: #ty) {
                    *self = *self * rhs;
                }
            }

            const impl ::cyclique::__private::core::convert::From<#ty> for #type_name {
                #[inline(always)]
                fn from(value: #ty) -> Self {
                    #from_expr
                }
            }

            const impl ::cyclique::__private::core::convert::From<#num::NonZero<#ty>> for #type_name {
                #[inline(always)]
                fn from(value: #num::NonZero<#ty>) -> Self {
                    Self::from(value.get())
                }
            }

            const impl #ops::Add<#num::NonZero<#ty>> for #type_name {
                type Output = Self;
                #[inline(always)]
                fn add(self, rhs: #num::NonZero<#ty>) -> Self {
                    #nonzero_add
                }
            }

            const impl #ops::Sub<#num::NonZero<#ty>> for #type_name {
                type Output = Self;
                #[inline(always)]
                fn sub(self, rhs: #num::NonZero<#ty>) -> Self {
                    #nonzero_sub
                }
            }

            const impl #ops::Mul<#num::NonZero<#ty>> for #type_name {
                type Output = Self;
                #[inline(always)]
                fn mul(self, rhs: #num::NonZero<#ty>) -> Self {
                    #nonzero_mul
                }
            }

            const impl #ops::AddAssign<#num::NonZero<#ty>> for #type_name {
                #[inline(always)]
                fn add_assign(&mut self, rhs: #num::NonZero<#ty>) {
                    *self = *self + rhs;
                }
            }

            const impl #ops::SubAssign<#num::NonZero<#ty>> for #type_name {
                #[inline(always)]
                fn sub_assign(&mut self, rhs: #num::NonZero<#ty>) {
                    *self = *self - rhs;
                }
            }

            const impl #ops::MulAssign<#num::NonZero<#ty>> for #type_name {
                #[inline(always)]
                fn mul_assign(&mut self, rhs: #num::NonZero<#ty>) {
                    *self = *self * rhs;
                }
            }
        });
    }
}

fn expand_nonzero_repr_impl(tokens: &mut pm2::TokenStream, type_name: &Ident, class: Class) {
    let mem = mem_path();
    let num = num_path();
    let core = quote!(::cyclique::__private::core);

    let body = match class {
        Class::Zst => quote! {
            #[inline(always)]
            fn try_into_nonzero(self) -> Option<Self::__NonZeroInner> {
                None
            }

            #[inline(always)]
            unsafe fn into_nonzero_unchecked(self) -> Self::__NonZeroInner {
                unsafe { #core::hint::unreachable_unchecked() }
            }

            #[inline(always)]
            unsafe fn from_nonzero_unchecked(repr: Self::__NonZeroInner) -> Self {
                match repr {}
            }
        },
        Class::Boundary(_) => quote! {
            #[inline(always)]
            fn try_into_nonzero(self) -> Option<Self::__NonZeroInner> {
                #num::NonZero::new(*self)
            }

            #[inline(always)]
            unsafe fn into_nonzero_unchecked(self) -> Self::__NonZeroInner {
                unsafe { #num::NonZero::new_unchecked(*self) }
            }

            #[inline(always)]
            unsafe fn from_nonzero_unchecked(repr: Self::__NonZeroInner) -> Self {
                Self::new(repr.get())
            }
        },
        Class::NonBoundary { .. } => {
            quote! {
                #[inline(always)]
                fn try_into_nonzero(self) -> Option<Self::__NonZeroInner> {
                    if *self == 0 {
                        None
                    } else {
                        Some(unsafe { #mem::transmute(self) })
                    }
                }

                #[inline(always)]
                unsafe fn into_nonzero_unchecked(self) -> Self::__NonZeroInner {
                    unsafe { #mem::transmute(self) }
                }

                #[inline(always)]
                unsafe fn from_nonzero_unchecked(repr: Self::__NonZeroInner) -> Self {
                    unsafe { #mem::transmute(repr) }
                }
            }
        }
    };

    tokens.extend(quote! {
        const unsafe impl ::cyclique::__private::NonZeroModulusRepr for #type_name {
            #body
        }

        const _: () = {
            assert!(
                #mem::size_of::<Option<::cyclique::NonZero<#type_name>>>()
                    == #mem::size_of::<#type_name>()
            );
        };
    });
}

fn expand_prime_modulus_impl(tokens: &mut pm2::TokenStream, type_name: &Ident, class: Class) {
    let body = match class {
        Class::Zst => return,
        Class::Boundary(repr) => {
            let bits = repr.bits();
            quote! {
                #[inline(always)]
                fn div_by_nonzero(lhs: Self, rhs: Self) -> Self {
                    let inverse = match ::cyclique::__private::inverse_mod_pow2(
                        *rhs as u128,
                        #bits,
                    ) {
                        Some(inverse) => inverse,
                        // SAFETY: a prime modulus makes every non-zero residue
                        // invertible, so this branch is unreachable.
                        None => unsafe { ::cyclique::__private::core::hint::unreachable_unchecked() },
                    };
                    Self::new((*lhs).wrapping_mul(inverse as #repr))
                }

                #[inline(always)]
                fn div_nonzero(lhs: Self, rhs: Self) -> ::cyclique::NonZero<Self> {
                    let quotient = Self::div_by_nonzero(lhs, rhs);
                    // SAFETY: the quotient of two non-zero residues modulo a
                    // prime is non-zero.
                    unsafe { ::cyclique::NonZero::<Self>::new_unchecked(quotient) }
                }
            }
        }
        Class::NonBoundary { repr, modulus, .. } => {
            let modulus = Literal::u128_unsuffixed(modulus);
            quote! {
                #[inline(always)]
                fn div_by_nonzero(lhs: Self, rhs: Self) -> Self {
                    let inverse = match ::cyclique::__private::inverse_mod_u128(
                        *rhs as u128,
                        #modulus,
                    ) {
                        Some(inverse) => inverse,
                        // SAFETY: a prime modulus makes every non-zero residue
                        // invertible, so this branch is unreachable.
                        None => unsafe { ::cyclique::__private::core::hint::unreachable_unchecked() },
                    };
                    Self::from(Self::__cyclique_mul_mod(*lhs, inverse as #repr))
                }

                #[inline(always)]
                fn div_nonzero(lhs: Self, rhs: Self) -> ::cyclique::NonZero<Self> {
                    let quotient = Self::div_by_nonzero(lhs, rhs);
                    // SAFETY: the quotient of two non-zero residues modulo a
                    // prime is non-zero.
                    unsafe { ::cyclique::NonZero::<Self>::new_unchecked(quotient) }
                }
            }
        }
    };

    tokens.extend(quote! {
        const impl ::cyclique::__private::PrimeModulusType for #type_name {
            #body
        }
    });
}

fn expand_modulus_arithmetic_impl(tokens: &mut pm2::TokenStream, type_name: &Ident, class: Class) {
    let body = match class {
        Class::Zst => quote! {
            #[inline(always)]
            fn add_residue(self, _rhs: Self) -> Self { self }

            #[inline(always)]
            fn sub_residue(self, _rhs: Self) -> Self { self }

            #[inline(always)]
            fn neg_residue(self) -> Self { self }

            #[inline(always)]
            fn mul_residue(self, _rhs: Self) -> Self { self }
        },
        Class::Boundary(_) => quote! {
            #[inline(always)]
            fn add_residue(self, rhs: Self) -> Self {
                Self::new((*self).wrapping_add(*rhs))
            }

            #[inline(always)]
            fn sub_residue(self, rhs: Self) -> Self {
                Self::new((*self).wrapping_sub(*rhs))
            }

            #[inline(always)]
            fn neg_residue(self) -> Self {
                Self::new((*self).wrapping_neg())
            }

            #[inline(always)]
            fn mul_residue(self, rhs: Self) -> Self {
                Self::new((*self).wrapping_mul(*rhs))
            }
        },
        Class::NonBoundary { .. } => quote! {
            #[inline(always)]
            fn add_residue(self, rhs: Self) -> Self {
                Self::from(Self::__cyclique_add_mod(*self, *rhs))
            }

            #[inline(always)]
            fn sub_residue(self, rhs: Self) -> Self {
                Self::from(Self::__cyclique_sub_mod(*self, *rhs))
            }

            #[inline(always)]
            fn neg_residue(self) -> Self {
                Self::from(Self::__cyclique_sub_mod(0, *self))
            }

            #[inline(always)]
            fn mul_residue(self, rhs: Self) -> Self {
                Self::from(Self::__cyclique_mul_mod(*self, *rhs))
            }
        },
    };

    tokens.extend(quote! {
        const impl ::cyclique::__private::ModulusArithmetic for #type_name {
            #body
        }
    });
}

fn expand_nonzero_mixed_impl(tokens: &mut pm2::TokenStream, type_name: &Ident, prime: bool) {
    let ops = ops_path();
    let nonzero = quote!(::cyclique::NonZero<#type_name>);

    tokens.extend(quote! {
        const impl #ops::Add<#nonzero> for #type_name {
            type Output = #type_name;

            #[inline(always)]
            fn add(self, rhs: #nonzero) -> #type_name {
                ::cyclique::__private::ModulusArithmetic::add_residue(self, rhs.get())
            }
        }

        const impl #ops::Sub<#nonzero> for #type_name {
            type Output = #type_name;

            #[inline(always)]
            fn sub(self, rhs: #nonzero) -> #type_name {
                ::cyclique::__private::ModulusArithmetic::sub_residue(self, rhs.get())
            }
        }

        const impl #ops::Mul<#nonzero> for #type_name {
            type Output = #type_name;

            #[inline(always)]
            fn mul(self, rhs: #nonzero) -> #type_name {
                ::cyclique::__private::ModulusArithmetic::mul_residue(self, rhs.get())
            }
        }
    });

    if prime {
        tokens.extend(quote! {
            const impl #ops::Div<#nonzero> for #type_name {
                type Output = #type_name;

                #[inline(always)]
                fn div(self, rhs: #nonzero) -> #type_name {
                    <Self as ::cyclique::__private::PrimeModulusType>::div_by_nonzero(
                        self,
                        rhs.get(),
                    )
                }
            }
        });
    }
}

fn expand_nonzero_mul_impl(
    tokens: &mut pm2::TokenStream,
    type_name: &Ident,
    class: Class,
    prime: bool,
) {
    if let Class::Zst = class {
        return;
    }

    let nonzero = quote!(::cyclique::NonZero<#type_name>);
    let (output, body) = if prime {
        (
            quote!(#nonzero),
            quote! {
                // SAFETY: a prime modulus has no zero divisors, so the
                // product of two non-zero residues is non-zero.
                unsafe {
                    ::cyclique::NonZero::<#type_name>::new_unchecked(
                        <Self as ::cyclique::__private::ModulusArithmetic>::mul_residue(lhs, rhs),
                    )
                }
            },
        )
    } else {
        (
            quote!(#type_name),
            quote! {
                <Self as ::cyclique::__private::ModulusArithmetic>::mul_residue(lhs, rhs)
            },
        )
    };

    tokens.extend(quote! {
        const impl ::cyclique::__private::NonZeroMul for #type_name {
            type MulOutput = #output;

            #[inline(always)]
            fn mul_nonzero(lhs: Self, rhs: Self) -> Self::MulOutput {
                #body
            }
        }
    });
}

fn expand_inverse_impl(tokens: &mut pm2::TokenStream, type_name: &Ident, class: Class) {
    let mem = mem_path();
    let num = num_path();

    let body = match class {
        Class::Zst => quote! {
            /// Returns the multiplicative inverse of this residue, if it exists.
            #[inline]
            pub fn recip(&self) -> Option<::cyclique::NonZero<Self>> {
                None
            }
        },
        Class::Boundary(repr) => {
            let bits = repr.bits();
            quote! {
                /// Returns the multiplicative inverse of this residue, if it exists.
                #[inline]
                pub fn recip(&self) -> Option<::cyclique::NonZero<Self>> {
                    let raw = match ::cyclique::__private::inverse_mod_pow2(
                        **self as u128,
                        #bits,
                    ) {
                        Some(raw) => raw,
                        None => return None,
                    };
                    let value = Self::new(raw as #repr);
                    Some(unsafe {
                        ::cyclique::NonZero::from_nonzero_repr(
                            #num::NonZero::new_unchecked(raw as #repr),
                        )
                    })
                }
            }
        }
        Class::NonBoundary { repr, modulus, .. } => {
            let modulus = Literal::u128_unsuffixed(modulus);
            quote! {
                /// Returns the multiplicative inverse of this residue, if it exists.
                #[inline]
                pub fn recip(&self) -> Option<::cyclique::NonZero<Self>> {
                    let raw = match ::cyclique::__private::inverse_mod_u128(
                        **self as u128,
                        #modulus,
                    ) {
                        Some(raw) => raw,
                        None => return None,
                    };
                    let value = Self::from(raw as #repr);
                    let _ = value;
                    Some(unsafe {
                        ::cyclique::NonZero::from_nonzero_repr(
                            #mem::transmute(raw as #repr),
                        )
                    })
                }
            }
        }
    };

    tokens.extend(quote! {
        const impl #type_name {
            #body
        }

        const impl ::cyclique::__private::InvertibleModulus for #type_name {
            #[inline]
            fn recip_nonzero(self) -> Option<::cyclique::NonZero<Self>> {
                self.recip()
            }
        }
    });
}

fn add_mod_body(repr: ReprType, modulus: u128, power_of_two: bool) -> pm2::TokenStream {
    let n = repr_literal(repr, modulus);
    let mask = repr_literal(repr, modulus - 1);
    if power_of_two {
        quote! { a.wrapping_add(b) & #mask }
    } else if modulus <= (1u128 << (repr.bits() - 1)) {
        quote! {
            let sum = a + b;
            if sum >= #n { sum - #n } else { sum }
        }
    } else {
        quote! {
            let (sum, carry) = a.overflowing_add(b);
            let (wrapped, borrow) = sum.overflowing_sub(#n);
            if carry | !borrow { wrapped } else { sum }
        }
    }
}

fn sub_mod_body(repr: ReprType, modulus: u128, power_of_two: bool) -> pm2::TokenStream {
    let n = repr_literal(repr, modulus);
    if power_of_two {
        let mask = repr_literal(repr, modulus - 1);
        quote! { a.wrapping_sub(b) & #mask }
    } else if modulus < (1u128 << (repr.bits() - 1)) {
        let signed = format_ident!("{}", same_width_signed(repr));
        quote! {
            let difference = a as #signed - b as #signed;
            if difference < 0 {
                (difference + #n as #signed) as #repr
            } else {
                difference as #repr
            }
        }
    } else {
        quote! {
            let (difference, borrow) = a.overflowing_sub(b);
            if borrow { difference.wrapping_add(#n) } else { difference }
        }
    }
}

fn neg_mod_body(repr: ReprType, modulus: u128, power_of_two: bool) -> pm2::TokenStream {
    let n = repr_literal(repr, modulus);
    let mask = repr_literal(repr, modulus - 1);
    if power_of_two {
        quote! { a.wrapping_neg() & #mask }
    } else {
        quote! {
            if a == 0 { 0 } else { #n - a }
        }
    }
}

fn mul_mod_body(repr: ReprType, modulus: u128) -> pm2::TokenStream {
    let n = repr_literal(repr, modulus);
    let mask = repr_literal(repr, modulus - 1);
    if modulus.is_power_of_two() {
        return quote! { a.wrapping_mul(b) & #mask };
    }
    if product_fits(repr, modulus, modulus - 1) {
        return quote! { a.wrapping_mul(b) % #n };
    }
    if let Some(wide) = repr.next() {
        return quote! {
            (((a as #wide) * (b as #wide)) % (#n as #wide)) as #repr
        };
    }
    if modulus <= (1u128 << 64) {
        return quote! { a.wrapping_mul(b) % #n };
    }
    montgomery_body(modulus)
}

fn montgomery_body(modulus: u128) -> pm2::TokenStream {
    match montgomery_constants(modulus) {
        Montgomery::Odd { nprime, r2 } => {
            let n = Literal::u128_suffixed(modulus);
            let nprime = Literal::u128_suffixed(nprime);
            let r2 = Literal::u128_suffixed(r2);
            quote! {
                let product = ::cyclique::__private::redc_mul(a, b, #n, #nprime);
                ::cyclique::__private::redc_mul(product, #r2, #n, #nprime)
            }
        }
        Montgomery::Even {
            odd,
            mask,
            nprime,
            r2,
            odd_inverse,
        } => {
            let odd = Literal::u128_suffixed(odd);
            let mask = Literal::u128_suffixed(mask);
            let nprime = Literal::u128_suffixed(nprime);
            let r2 = Literal::u128_suffixed(r2);
            let odd_inverse = Literal::u128_suffixed(odd_inverse);
            quote! {
                let low = a.wrapping_mul(b) & #mask;
                let a_mont = ::cyclique::__private::redc_mul(a, #r2, #odd, #nprime);
                let b_mont = ::cyclique::__private::redc_mul(b, #r2, #odd, #nprime);
                let product =
                    ::cyclique::__private::redc_mul(a_mont, b_mont, #odd, #nprime);
                let residue = ::cyclique::__private::redc(product, 0, #odd, #nprime);
                let factor = (low.wrapping_sub(residue) & #mask)
                    .wrapping_mul(#odd_inverse)
                    & #mask;
                residue.wrapping_add(factor.wrapping_mul(#odd))
            }
        }
    }
}

/// Whether `a * b` stays within `repr` for `a < modulus` and `b <= bound`.
fn product_fits(repr: ReprType, modulus: u128, bound: u128) -> bool {
    bound <= repr.max_value() / (modulus - 1)
}

fn mul_expr(
    repr: ReprType,
    modulus: u128,
    power_of_two: bool,
    a: pm2::TokenStream,
    b: pm2::TokenStream,
    bound: u128,
) -> pm2::TokenStream {
    if !power_of_two && product_fits(repr, modulus, bound) {
        quote! { Self::__cyclique_mul_mod_small(#a, #b) }
    } else {
        quote! { Self::__cyclique_mul_mod(#a, #b) }
    }
}

fn reduce_expr(
    repr: ReprType,
    modulus: u128,
    power_of_two: bool,
    primitive: Primitive,
    value: pm2::TokenStream,
) -> pm2::TokenStream {
    let n = repr_literal(repr, modulus);
    if power_of_two {
        let mask = repr_literal(repr, modulus - 1);
        return quote! { ((#value) as #repr) & #mask };
    }
    let ty = primitive.ty();
    match primitive.kind {
        PrimitiveKind::Unsigned(bits) => {
            if let Some(bits) = bits {
                if modulus > max_unsigned(bits) {
                    quote! { (#value) as #repr }
                } else {
                    quote! { (((#value) % (#n as #ty)) as #repr) }
                }
            } else {
                let modulus_u128 = Literal::u128_suffixed(modulus);
                quote! {
                    if #modulus_u128 <= <#ty>::MAX as u128 {
                        (((#value) % (#n as #ty)) as #repr)
                    } else {
                        (#value) as #repr
                    }
                }
            }
        }
        PrimitiveKind::Signed(bits) => {
            if let Some(bits) = bits {
                if modulus > max_signed(bits) {
                    quote! {
                        if (#value) < 0 {
                            (#n).wrapping_add((#value) as #repr)
                        } else {
                            (#value) as #repr
                        }
                    }
                } else {
                    quote! { (((#value).rem_euclid(#n as #ty)) as #repr) }
                }
            } else {
                let modulus_u128 = Literal::u128_suffixed(modulus);
                quote! {
                    if #modulus_u128 <= <#ty>::MAX as u128 {
                        ((#value).rem_euclid(#n as #ty)) as #repr
                    } else if (#value) < 0 {
                        (#n).wrapping_add((#value) as #repr)
                    } else {
                        (#value) as #repr
                    }
                }
            }
        }
    }
}
