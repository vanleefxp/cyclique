/// Primitive integer type that can receive a quotient from modulus operations.
///
/// The associated bounds describe the range that the type can represent. A
/// generated quotient method embeds a compile-time assertion so choosing a type
/// that is too narrow fails at compile time.
pub const trait Quotient: Copy {
    /// Smallest value this type can represent.
    const MIN: i128;
    /// Largest value this type can represent.
    const MAX: u128;

    /// Converts a non-negative quotient.
    fn from_u128(value: u128) -> Self;

    /// Converts a signed quotient.
    fn from_i128(value: i128) -> Self;
}

macro_rules! impl_quotient {
    ($($ty:ty),* $(,)?) => {
        $(
            const impl Quotient for $ty {
                const MIN: i128 = <$ty>::MIN as i128;
                const MAX: u128 = <$ty>::MAX as u128;

                #[inline(always)]
                fn from_u128(value: u128) -> Self {
                    value as $ty
                }

                #[inline(always)]
                fn from_i128(value: i128) -> Self {
                    value as $ty
                }
            }
        )*
    };
}

impl_quotient!(
    u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize,
);

/// Computes the quotient discarded when adding `rhs` to a residue.
///
/// This trait is an implementation detail of the generated
/// `add_with_quotient` methods. `rhs` may be another residue of the same
/// modulus type or a primitive integer, and `Q` is the caller-selected
/// quotient type. Every implementation asserts `Q`'s range at compile time, so
/// an unsuitable quotient type is rejected instead of silently truncating.
pub const trait AddWithQuotient<Rhs, Q: const Quotient> {
    /// The returned remainder type.
    type Remainder;
    /// Adds `rhs` to this residue and returns the quotient and residue.
    fn add_with_quotient(self, rhs: Rhs) -> (Q, Self::Remainder);
}

/// Computes the quotient discarded when subtracting `rhs` from a residue.
///
/// This trait is an implementation detail of the generated
/// `sub_with_quotient` methods. See [`AddWithQuotient`] for the meaning of the
/// parameters.
pub const trait SubWithQuotient<Rhs, Q: const Quotient> {
    /// The returned remainder type.
    type Remainder;
    /// Subtracts `rhs` from this residue and returns the quotient and residue.
    fn sub_with_quotient(self, rhs: Rhs) -> (Q, Self::Remainder);
}

/// Computes the quotient discarded when multiplying a residue by `rhs`.
///
/// This trait is an implementation detail of the generated
/// `mul_with_quotient` methods. See [`AddWithQuotient`] for the meaning of the
/// parameters.
pub const trait MulWithQuotient<Rhs, Q: const Quotient> {
    /// The returned remainder type.
    type Remainder;
    /// Multiplies this residue by `rhs` and returns the quotient and residue.
    fn mul_with_quotient(self, rhs: Rhs) -> (Q, Self::Remainder);
}
