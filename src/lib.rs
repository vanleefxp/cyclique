#![feature(
    const_trait_impl,
    const_clone,
    const_default,
    const_ops,
    const_convert,
    decl_macro,
    trait_alias
)]
#![cfg_attr(not(test), deny(clippy::unwrap_used))]
#![doc = include_str!("../README.md")]
#![cfg_attr(not(feature = "std"), no_std)]

use core::ops::{Add, AddAssign, Deref, Mul, MulAssign, Neg, Sub, SubAssign};

mod nonzero;
pub mod ops;
pub mod rounding;
mod signed;

pub use cyclique_macro::new_modulus_type;
pub use nonzero::NonZero;
pub use signed::Signed;

#[doc(hidden)]
pub mod __private {
    pub use core;

    /// Reduces a rounded value modulo `modulus` into `0..modulus`.
    #[doc(hidden)]
    #[inline(always)]
    pub const fn reduce_mod_f64(value: f64, modulus: f64) -> f64 {
        crate::rem_euclid_f64(value, modulus)
    }

    /// Divides a 256-bit value by a 128-bit modulus, returning `(quotient, remainder)`.
    #[doc(hidden)]
    pub const fn div_rem_u256(high: u128, low: u128, modulus: u128) -> (u128, u128) {
        let mut remainder = 0u128;
        let mut quotient = 0u128;
        let mut index = 256u32;

        while index > 0 {
            index -= 1;
            let bit = if index >= 128 {
                (high >> (index - 128)) & 1
            } else {
                (low >> index) & 1
            };
            let carry = remainder >> 127;
            remainder = (remainder << 1) | bit;

            if carry != 0 || remainder >= modulus {
                remainder = remainder.wrapping_sub(modulus);
                if index < 128 {
                    quotient |= 1u128 << index;
                }
            }
        }

        (quotient, remainder)
    }

    pub use crate::nonzero::{
        InvertibleModulus, ModulusArithmetic, NonZeroModulusRepr, NonZeroMul, PrimeModulusType,
    };

    /// Expands to the generated `serde` implementations when the feature is enabled.
    #[cfg(feature = "serde")]
    pub macro serde_impls($($tokens:tt)*) {
        $($tokens)*
    }

    /// Discards the generated `serde` implementations when the feature is disabled.
    #[cfg(not(feature = "serde"))]
    pub macro serde_impls($($tokens:tt)*) {}

    /// Expands to the generated `rkyv` implementations when the feature is enabled.
    #[cfg(feature = "rkyv")]
    pub macro rkyv_impls($($tokens:tt)*) {
        $($tokens)*
    }

    /// Discards the generated `rkyv` implementations when the feature is disabled.
    #[cfg(not(feature = "rkyv"))]
    pub macro rkyv_impls($($tokens:tt)*) {}

    /// Expands to generated `num_traits` implementations when the `num` feature is enabled.
    #[cfg(feature = "num")]
    pub macro num_impls($($tokens:tt)*) {
        $($tokens)*
    }

    /// Discards generated `num_traits` implementations when the `num` feature is disabled.
    #[cfg(not(feature = "num"))]
    pub macro num_impls($($tokens:tt)*) {}

    /// Re-export used by the generated code when the `num` feature is enabled.
    #[cfg(feature = "num")]
    pub use num_traits;

    /// Re-export used by the generated code when the `serde` feature is enabled.
    #[cfg(feature = "serde")]
    pub use serde;

    /// Re-export used by the generated code when the `rkyv` feature is enabled.
    #[cfg(feature = "rkyv")]
    pub use rkyv;

    /// Error returned when a serialized value is not a valid residue of its
    /// modulus type.
    #[cfg(feature = "rkyv")]
    #[derive(Debug)]
    pub struct ResidueOutOfRange {
        type_name: &'static str,
    }

    #[cfg(feature = "rkyv")]
    impl ResidueOutOfRange {
        /// Creates a new error for the named modulus type.
        #[inline(always)]
        pub const fn new(type_name: &'static str) -> Self {
            Self { type_name }
        }
    }

    #[cfg(feature = "rkyv")]
    impl core::fmt::Display for ResidueOutOfRange {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            write!(
                f,
                "value out of range for modulus type `{}`",
                self.type_name
            )
        }
    }

    #[cfg(feature = "rkyv")]
    impl core::error::Error for ResidueOutOfRange {}

    /// Splits a signed value into its floor quotient and non-negative
    /// remainder modulo `modulus`.
    ///
    /// A zero `modulus` encodes `2^128`, matching the encoding of
    /// `ModulusType::DIVISOR`. The remainder is always in `0..modulus`.
    #[doc(hidden)]
    #[inline(always)]
    pub const fn div_floor_rem_i128(value: i128, modulus: u128) -> (i128, u128) {
        if modulus == 0 {
            let quotient = if value < 0 { -1 } else { 0 };
            (quotient, value as u128)
        } else if modulus > i128::MAX as u128 {
            // `|value|` is at most `2^127` here, so the quotient is `-1` or
            // `0` and the remainder is the value adjusted by one modulus.
            let quotient = if value < 0 { -1 } else { 0 };
            let remainder = if value < 0 {
                modulus - value.unsigned_abs()
            } else {
                value as u128
            };
            (quotient, remainder)
        } else {
            let modulus = modulus as i128;
            (value.div_euclid(modulus), value.rem_euclid(modulus) as u128)
        }
    }

    /// Returns `floor((a + b) / modulus)` for a non-negative `b`.
    ///
    /// `a` must be a residue (`a < modulus`) and a zero `modulus` encodes
    /// `2^128`.
    #[doc(hidden)]
    #[inline(always)]
    pub const fn add_quotient_u128(a: u128, b: u128, modulus: u128) -> u128 {
        if modulus == 0 {
            return a.overflowing_add(b).1 as u128;
        }
        let b_quotient = b / modulus;
        let b_remainder = b % modulus;
        b_quotient + (a >= modulus - b_remainder) as u128
    }

    /// Returns `floor((a + b) / modulus)` for a signed `b`.
    ///
    /// `a` must be a residue (`a < modulus`) and a zero `modulus` encodes
    /// `2^128`.
    #[doc(hidden)]
    #[inline(always)]
    pub const fn add_quotient_i128(a: u128, b: i128, modulus: u128) -> i128 {
        let (b_quotient, b_remainder) = div_floor_rem_i128(b, modulus);
        let carry = if modulus == 0 {
            a.overflowing_add(b_remainder).1
        } else {
            a >= modulus - b_remainder
        };
        b_quotient + carry as i128
    }

    /// Returns `floor((a - b) / modulus)` for a non-negative `b`.
    ///
    /// `a` must be a residue (`a < modulus`) and a zero `modulus` encodes
    /// `2^128`. `modulus` must not encode `1`; the zero-sized modulus is
    /// handled by the generated code because its quotient can exceed the
    /// `i128` range.
    #[doc(hidden)]
    #[inline(always)]
    pub const fn sub_quotient_u128(a: u128, b: u128, modulus: u128) -> i128 {
        if modulus == 0 {
            return -((a < b) as i128);
        }
        let b_quotient = b / modulus;
        let b_remainder = b % modulus;
        -(b_quotient as i128) - (a < b_remainder) as i128
    }

    /// Returns `floor((a - b) / modulus)` for a signed `b`.
    ///
    /// `a` must be a residue (`a < modulus`) and a zero `modulus` encodes
    /// `2^128`. `modulus` must not encode `1`; the zero-sized modulus is
    /// handled by the generated code for the same reason as
    /// [`sub_quotient_u128`].
    #[doc(hidden)]
    #[inline(always)]
    pub const fn sub_quotient_i128(a: u128, b: i128, modulus: u128) -> i128 {
        let (b_quotient, b_remainder) = div_floor_rem_i128(b, modulus);
        -b_quotient - (a < b_remainder) as i128
    }

    /// Returns `floor((a * b) / modulus)` for a non-negative `b`.
    ///
    /// `a` must be a residue (`a < modulus`) and a zero `modulus` encodes
    /// `2^128`.
    #[doc(hidden)]
    #[inline(always)]
    pub const fn mul_quotient_u128(a: u128, b: u128, modulus: u128) -> u128 {
        let (low, high) = wide_mul(a, b);
        if modulus == 0 {
            high
        } else {
            div_rem_u256(high, low, modulus).0
        }
    }

    /// Returns `floor((a * b) / modulus)` for a signed `b`.
    ///
    /// `a` must be a residue (`a < modulus`) and a zero `modulus` encodes
    /// `2^128`.
    #[doc(hidden)]
    #[inline(always)]
    pub const fn mul_quotient_i128(a: u128, b: i128, modulus: u128) -> i128 {
        if b >= 0 {
            mul_quotient_u128(a, b as u128, modulus) as i128
        } else {
            let magnitude = b.unsigned_abs();
            let (low, high) = wide_mul(a, magnitude);
            let (positive_quotient, remainder) = if modulus == 0 {
                (high, low)
            } else {
                div_rem_u256(high, low, modulus)
            };
            -(positive_quotient as i128) - (remainder != 0) as i128
        }
    }

    /// Multiply two 128-bit integers into a full 256-bit product.
    ///
    /// The returned pair is `(low, high)`.
    #[inline(always)]
    pub const fn wide_mul(a: u128, b: u128) -> (u128, u128) {
        let a_low = a as u64 as u128;
        let a_high = a >> 64;
        let b_low = b as u64 as u128;
        let b_high = b >> 64;

        let low_low = a_low * b_low;
        let low_high = a_low * b_high;
        let high_low = a_high * b_low;
        let high_high = a_high * b_high;

        let middle = (low_low >> 64) + (low_high as u64 as u128) + (high_low as u64 as u128);
        let low = ((middle as u64 as u128) << 64) | (low_low as u64 as u128);
        let high = high_high + (low_high >> 64) + (high_low >> 64) + (middle >> 64);
        (low, high)
    }

    /// Montgomery reduction of the 256-bit value `high * 2^128 + low` modulo
    /// the odd modulus `n`.
    ///
    /// `nprime` must satisfy `nprime = -n^-1 (mod 2^128)`.
    #[inline(always)]
    pub const fn redc(low: u128, high: u128, n: u128, nprime: u128) -> u128 {
        let factor = low.wrapping_mul(nprime);
        let (factor_low, factor_high) = wide_mul(factor, n);
        let (_, carry_low) = low.overflowing_add(factor_low);
        let (sum, carry_high) = high.overflowing_add(factor_high);
        let (sum, carry_extra) = sum.overflowing_add(carry_low as u128);
        let carry = carry_high | carry_extra;
        let reduced = sum.wrapping_sub(n);
        if carry || sum >= n { reduced } else { sum }
    }

    /// Multiply `a` and `b` and Montgomery-reduce the product modulo the odd
    /// modulus `n`.
    #[inline(always)]
    pub const fn redc_mul(a: u128, b: u128, n: u128, nprime: u128) -> u128 {
        let (low, high) = wide_mul(a, b);
        redc(low, high, n, nprime)
    }

    /// Add two integers modulo `modulus` without overflowing.
    #[inline(always)]
    pub const fn add_mod_u128(a: u128, b: u128, modulus: u128) -> u128 {
        let sum = a.wrapping_add(b);
        if sum >= modulus { sum - modulus } else { sum }
    }

    /// Multiply two integers modulo `modulus` without overflowing.
    #[inline(always)]
    pub const fn mul_mod_u128(a: u128, b: u128, modulus: u128) -> u128 {
        let mut result = 0;
        let mut a = a % modulus;
        let mut b = b;
        while b > 0 {
            if b & 1 == 1 {
                result = add_mod_u128(result, a, modulus);
            }
            a = add_mod_u128(a, a, modulus);
            b >>= 1;
        }
        result
    }

    /// Returns the inverse of `value` modulo `modulus`, if it exists.
    #[inline(always)]
    pub const fn inverse_mod_u128(value: u128, modulus: u128) -> Option<u128> {
        if modulus <= 1 {
            return None;
        }
        let value = value % modulus;
        if value == 0 {
            return None;
        }
        let mut t = 0;
        let mut new_t = 1;
        let mut r = modulus;
        let mut new_r = value;
        while new_r != 0 {
            let q = r / new_r;
            let product = mul_mod_u128(q, new_t, modulus);
            let next_t = if t >= product {
                t - product
            } else {
                modulus - (product - t)
            };
            t = new_t;
            new_t = next_t;
            let next_r = r - q * new_r;
            r = new_r;
            new_r = next_r;
        }
        if r == 1 { Some(t) } else { None }
    }

    /// Returns the inverse of `value` modulo `2^bits`, if it exists.
    #[inline(always)]
    pub const fn inverse_mod_pow2(value: u128, bits: u32) -> Option<u128> {
        if bits == 0 || value & 1 == 0 {
            return None;
        }
        if bits < 128 {
            inverse_mod_u128(value, 1u128 << bits)
        } else {
            let mut inverse = value;
            let mut i = 0;
            while i < 7 {
                inverse = inverse.wrapping_mul(2u128.wrapping_sub(value.wrapping_mul(inverse)));
                i += 1;
            }
            Some(inverse)
        }
    }
}

/// Conversion of a modulus type's divisor to a primitive numeric type.
///
/// The trait is implemented only for target types that can represent the
/// modulus exactly.
pub const trait DivisorAs<T>: ModulusType {
    /// Returns the modulus as `T`.
    #[doc(hidden)]
    fn __divisor() -> T;
}

const fn rem_euclid_f64(value: f64, modulus: f64) -> f64 {
    let remainder = value % modulus;
    if remainder < 0.0 {
        remainder + modulus
    } else {
        remainder
    }
}

/// Floating-point types accepted by [`ModulusFromFloat`].
pub const trait FloatInput: Copy {
    /// Converts to `f64` without changing the represented value.
    fn into_f64(self) -> f64;
}

const impl FloatInput for f32 {
    #[inline(always)]
    fn into_f64(self) -> f64 {
        self as f64
    }
}

const impl FloatInput for f64 {
    #[inline(always)]
    fn into_f64(self) -> f64 {
        self
    }
}

/// Construction of residues from floating-point values.
///
/// Values are rounded first, then reduced modulo the modulus. The ratio
/// variants multiply the ratio by the modulus before applying the same
/// rounding and reduction.
pub const trait ModulusFromFloat<F: const FloatInput>:
    const ModulusType + const DivisorAs<F>
{
    /// Rounds `value` with `M`, then reduces it modulo the modulus.
    fn from_float<M: const crate::rounding::RoundMode<F>>(value: F) -> Self;

    /// Converts `ratio * modulus` with rounding mode `M`.
    fn from_ratio<M: const crate::rounding::RoundMode<F>>(ratio: F) -> Self;
}

/// Arithmetics that all modulus types must support, including addition, subtraction, multiplication with primitive integer types and
/// negation (additive inverse).
/// This is used as a bound of [`ModulusType`].
#[doc(hidden)]
pub const trait ModulusCommonArith = const Add<u8, Output = Self>
    + const Add<u16, Output = Self>
    + const Add<u32, Output = Self>
    + const Add<u64, Output = Self>
    + const Add<u128, Output = Self>
    + const Add<usize, Output = Self>
    + const Add<i8, Output = Self>
    + const Add<i16, Output = Self>
    + const Add<i32, Output = Self>
    + const Add<i64, Output = Self>
    + const Add<i128, Output = Self>
    + const Add<isize, Output = Self>
    + const Sub<u8, Output = Self>
    + const Sub<u16, Output = Self>
    + const Sub<u32, Output = Self>
    + const Sub<u64, Output = Self>
    + const Sub<u128, Output = Self>
    + const Sub<usize, Output = Self>
    + const Sub<i8, Output = Self>
    + const Sub<i16, Output = Self>
    + const Sub<i32, Output = Self>
    + const Sub<i64, Output = Self>
    + const Sub<i128, Output = Self>
    + const Sub<isize, Output = Self>
    + const Mul<u8, Output = Self>
    + const Mul<u16, Output = Self>
    + const Mul<u32, Output = Self>
    + const Mul<u64, Output = Self>
    + const Mul<u128, Output = Self>
    + const Mul<usize, Output = Self>
    + const Mul<i8, Output = Self>
    + const Mul<i16, Output = Self>
    + const Mul<i32, Output = Self>
    + const Mul<i64, Output = Self>
    + const Mul<i128, Output = Self>
    + const Mul<isize, Output = Self>
    + const AddAssign<u8>
    + const AddAssign<u16>
    + const AddAssign<u32>
    + const AddAssign<u64>
    + const AddAssign<u128>
    + const AddAssign<usize>
    + const AddAssign<i8>
    + const AddAssign<i16>
    + const AddAssign<i32>
    + const AddAssign<i64>
    + const AddAssign<i128>
    + const AddAssign<isize>
    + const SubAssign<u8>
    + const SubAssign<u16>
    + const SubAssign<u32>
    + const SubAssign<u64>
    + const SubAssign<u128>
    + const SubAssign<usize>
    + const SubAssign<i8>
    + const SubAssign<i16>
    + const SubAssign<i32>
    + const SubAssign<i64>
    + const SubAssign<i128>
    + const SubAssign<isize>
    + const MulAssign<u8>
    + const MulAssign<u16>
    + const MulAssign<u32>
    + const MulAssign<u64>
    + const MulAssign<u128>
    + const MulAssign<usize>
    + const MulAssign<i8>
    + const MulAssign<i16>
    + const MulAssign<i32>
    + const MulAssign<i64>
    + const MulAssign<i128>
    + const MulAssign<isize>
    + const Neg<Output = Self>;

pub const trait ModulusType:
    const Clone + Copy + const Default + const ModulusCommonArith + const Deref<Target = Self::Repr>
{
    /// The internal representation type, which is the smallest integer type that can hold all remainder values under the current divisor
    type Repr: Sized + Copy;

    /// The inner type used by [`cyclique::NonZero`](NonZero).
    ///
    /// This is automatically generated by [`new_modulus_type!`] macro. Not public API.
    /// - For non-boundary modulus type, this is `pattern_type!(Self::Repr is 1..Self::DIVISOR)`.
    /// - For boundary modulus type, this is [`num::NonZero`](core::num::NonZero)`<Self::Repr>`.
    /// - For modulus type with only 1 value, this is the never type (`!`).
    #[doc(hidden)]
    type __NonZeroInner;

    /// The divisor of the modulus type.
    ///
    /// Zero encodes `2^BITS`, where `BITS` is the width of [`Self::Repr`]. In
    /// that case every value of the representation is a valid residue and the
    /// arithmetic wraps around.
    const DIVISOR: Self::Repr;

    /// Returns the actual modulus as `T`.
    ///
    /// Unlike [`Self::DIVISOR`], this returns the real modulus for boundary
    /// types (for example `256` instead of the zero encoding).
    #[inline(always)]
    fn divisor<T>() -> T
    where
        Self: const DivisorAs<T>,
    {
        <Self as DivisorAs<T>>::__divisor()
    }
}

/// A modulus type with self-addition / subtraction enabled
pub const trait ModulusAddSelf = const ModulusType
    + const Add<Output = Self>
    + const Sub<Output = Self>
    + const AddAssign
    + const SubAssign;

/// A modulus type with self-multiplication enabled
pub const trait ModulusMulSelf = const ModulusType + const Mul<Output = Self> + const MulAssign;
