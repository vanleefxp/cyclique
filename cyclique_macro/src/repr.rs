use proc_macro2::Literal;
use quote::{ToTokens, quote};

#[derive(Debug, Copy, Hash)]
#[derive_const(PartialEq, Eq, PartialOrd, Ord, Clone)]
pub enum ReprType {
    U8,
    U16,
    U32,
    U64,
    U128,
}

#[derive(Debug, Copy, Hash)]
#[derive_const(PartialEq, Eq, PartialOrd, Ord, Clone)]
pub enum ReprTypeOrZst {
    Zst,
    NonZero(ReprType),
}

const impl ReprType {
    pub fn from_variant_count(count: u128) -> Option<Self> {
        if count == 1 {
            None
        } else if count == 0 {
            Some(Self::U128)
        } else if count <= (1 << 8) {
            Some(Self::U8)
        } else if count <= (1 << 16) {
            Some(Self::U16)
        } else if count <= (1 << 32) {
            Some(Self::U32)
        } else if count <= (1 << 64) {
            Some(Self::U64)
        } else {
            Some(Self::U128)
        }
    }

    pub fn next(&self) -> Option<Self> {
        use ReprType::*;
        match *self {
            U8 => Some(U16),
            U16 => Some(U32),
            U32 => Some(U64),
            U64 => Some(U128),
            U128 => None,
        }
    }

    /// Number of bits of the representation type.
    pub fn bits(&self) -> u32 {
        use ReprType::*;
        match *self {
            U8 => 8,
            U16 => 16,
            U32 => 32,
            U64 => 64,
            U128 => 128,
        }
    }

    /// Largest value representable by the representation type.
    pub fn max_value(&self) -> u128 {
        let bits = self.bits();
        if bits == 128 {
            u128::MAX
        } else {
            (1u128 << bits) - 1
        }
    }
}

const impl ReprTypeOrZst {
    fn from_variant_count(count: u128) -> Self {
        if let Some(count) = ReprType::from_variant_count(count) {
            Self::NonZero(count)
        } else {
            Self::Zst
        }
    }
}

impl ToTokens for ReprType {
    fn to_tokens(&self, tokens: &mut proc_macro2::TokenStream) {
        use ReprType::*;
        tokens.extend(match *self {
            U8 => quote!(u8),
            U16 => quote!(u16),
            U32 => quote!(u32),
            U64 => quote!(u64),
            U128 => quote!(u128),
        })
    }
}

const impl From<ReprType> for ReprTypeOrZst {
    fn from(value: ReprType) -> Self {
        ReprTypeOrZst::NonZero(value)
    }
}

const impl TryFrom<ReprTypeOrZst> for ReprType {
    type Error = ();
    fn try_from(value: ReprTypeOrZst) -> Result<Self, Self::Error> {
        if let ReprTypeOrZst::NonZero(value) = value {
            Ok(value)
        } else {
            Err(())
        }
    }
}

impl ToTokens for ReprTypeOrZst {
    fn to_tokens(&self, tokens: &mut proc_macro2::TokenStream) {
        if let Self::NonZero(value) = self {
            value.to_tokens(tokens);
        } else {
            tokens.extend(quote!(()));
        }
    }
}

#[derive(Debug, Copy, Hash)]
#[derive_const(PartialEq, Eq, PartialOrd, Ord, Clone)]
pub struct Divisor {
    count: u128,
    repr_type: ReprTypeOrZst,
}

const impl Divisor {
    pub fn new(value: u128) -> Self {
        Self {
            count: value,
            repr_type: ReprTypeOrZst::from_variant_count(value),
        }
    }
    #[inline(always)]
    pub fn count(&self) -> u128 {
        self.count
    }
    #[inline(always)]
    pub fn repr_type(&self) -> ReprTypeOrZst {
        self.repr_type
    }
    pub fn is_boundary(&self) -> bool {
        let value = self.count;
        value <= 1
            || value == (1 << 8)
            || value == (1 << 16)
            || value == (1 << 32)
            || value == (1 << 64)
    }

    pub fn is_power_of_two(&self) -> bool {
        self.count.is_power_of_two()
    }
}

impl Divisor {
    /// Checks whether the divisor is proven prime.
    ///
    /// Values up to `u64::MAX` use a deterministic test. Larger values are
    /// deliberately never considered prime: without a verified primality
    /// proof, generating division, inverses, or the prime `NonZero` product
    /// could make `NonZero` unsound for a composite modulus. A larger prime
    /// therefore only loses prime-only methods; it is never misclassified as
    /// prime.
    pub fn is_prime(&self) -> bool {
        self.count <= u64::MAX as u128 && is_prime_u128(self.count)
    }
}

fn is_prime_u128(n: u128) -> bool {
    if n < 2 {
        return false;
    }
    const SMALL_PRIMES: [u128; 16] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53];
    for prime in SMALL_PRIMES {
        if n == prime {
            return true;
        }
        if n.is_multiple_of(prime) {
            return false;
        }
    }

    let s = (n - 1).trailing_zeros();
    let d = (n - 1) >> s;
    let bases: &[u128] = if n <= u64::MAX as u128 {
        &[2, 325, 9375, 28178, 450775, 9780504, 1795265022]
    } else {
        &SMALL_PRIMES
    };

    'next_base: for &base in bases {
        let base = base % n;
        if base == 0 {
            continue;
        }
        let mut x = pow_mod_u128(base, d, n);
        if x == 1 || x == n - 1 {
            continue;
        }
        for _ in 1..s {
            x = mul_mod_u128(x, x, n);
            if x == n - 1 {
                continue 'next_base;
            }
            if x == 1 {
                return false;
            }
        }
        return false;
    }
    true
}

/// Multiplies two `u128` values modulo `modulus` without overflowing.
fn mul_mod_u128(mut a: u128, mut b: u128, modulus: u128) -> u128 {
    if modulus == 1 {
        return 0;
    }
    let mut result = 0;
    a %= modulus;
    while b > 0 {
        if b & 1 == 1 {
            result = if result >= modulus - a {
                result - (modulus - a)
            } else {
                result + a
            };
        }
        a = if a >= modulus - a {
            a - (modulus - a)
        } else {
            a + a
        };
        b >>= 1;
    }
    result
}

fn pow_mod_u128(mut base: u128, mut exponent: u128, modulus: u128) -> u128 {
    let mut result = 1 % modulus;
    base %= modulus;
    while exponent > 0 {
        if exponent & 1 == 1 {
            result = mul_mod_u128(result, base, modulus);
        }
        base = mul_mod_u128(base, base, modulus);
        exponent >>= 1;
    }
    result
}

#[derive(Debug, Copy, Hash)]
#[derive_const(PartialEq, Eq, PartialOrd, Ord, Clone)]
pub struct NonBoundaryDivisor {
    count: u128,
    repr_type: ReprType,
}

const impl NonBoundaryDivisor {
    #[inline(always)]
    pub fn count(&self) -> u128 {
        self.count
    }
    #[inline(always)]
    pub fn repr_type(&self) -> ReprType {
        self.repr_type
    }
}

const impl TryFrom<Divisor> for NonBoundaryDivisor {
    type Error = ();
    fn try_from(value: Divisor) -> Result<Self, Self::Error> {
        if value.is_boundary() {
            return Err(());
        }
        let Divisor { count, repr_type } = value;
        Ok(Self {
            count,
            repr_type: repr_type.try_into()?,
        })
    }
}

impl ToTokens for NonBoundaryDivisor {
    fn to_tokens(&self, tokens: &mut proc_macro2::TokenStream) {
        tokens.extend(repr_literal(self.repr_type, self.count).into_token_stream());
    }
}

/// Build a suffixed integer literal with the given representation type.
pub fn repr_literal(repr: ReprType, value: u128) -> Literal {
    use ReprType::*;
    match repr {
        U8 => Literal::u8_suffixed(value as u8),
        U16 => Literal::u16_suffixed(value as u16),
        U32 => Literal::u32_suffixed(value as u32),
        U64 => Literal::u64_suffixed(value as u64),
        U128 => Literal::u128_suffixed(value),
    }
}

/// Precomputed constants for Montgomery multiplication modulo a 128-bit odd
/// modulus, or modulo the odd part of a 128-bit even modulus.
#[derive(Debug, Clone, Copy)]
pub enum Montgomery {
    /// The modulus itself is odd.
    Odd { nprime: u128, r2: u128 },
    /// The modulus is `2^shift * odd` with `odd > 1` odd.
    Even {
        odd: u128,
        mask: u128,
        nprime: u128,
        r2: u128,
        odd_inverse: u128,
    },
}

/// Compute the constants needed by [`Montgomery`] for a modulus that does not
/// fit in a `u64` and is not a power of two.
pub fn montgomery_constants(modulus: u128) -> Montgomery {
    if modulus & 1 == 1 {
        let nprime = inverse_mod_2_128(modulus).wrapping_neg();
        Montgomery::Odd {
            nprime,
            r2: pow2_mod(256, modulus),
        }
    } else {
        let shift = modulus.trailing_zeros();
        let odd = modulus >> shift;
        let mask = (1u128 << shift) - 1;
        let inverse = inverse_mod_2_128(odd);
        Montgomery::Even {
            odd,
            mask,
            nprime: inverse.wrapping_neg(),
            r2: pow2_mod(256, odd),
            odd_inverse: inverse & mask,
        }
    }
}

/// Multiplicative inverse of an odd number modulo `2^128`.
fn inverse_mod_2_128(value: u128) -> u128 {
    // Newton iteration doubles the number of correct bits: starting from the
    // inverse modulo 2, seven steps reach the inverse modulo 2^128.
    let mut inverse = 1u128;
    for _ in 0..7 {
        inverse = inverse.wrapping_mul(2u128.wrapping_sub(value.wrapping_mul(inverse)));
    }
    inverse
}

/// Compute `2^exponent mod modulus`.
fn pow2_mod(exponent: u32, modulus: u128) -> u128 {
    let mut result = 1u128 % modulus;
    for _ in 0..exponent {
        let distance = modulus - result;
        result = if result >= distance {
            result - distance
        } else {
            result + result
        };
    }
    result
}

#[cfg(test)]
mod prime_tests {
    use super::Divisor;

    // 2^127 - 1 is a Mersenne prime, but is intentionally treated as
    // not-proven by the prime gate.
    const BIG_PRIME: u128 = (1u128 << 127) - 1;

    #[test]
    fn large_primes_are_not_treated_as_proven() {
        assert!(!Divisor::new(BIG_PRIME).is_prime());
    }
}
