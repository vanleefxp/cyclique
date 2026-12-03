use crate::nonzero::NonZeroModulusRepr;
use crate::NonZero;

/// A residue with an explicit sign.
///
/// `Positive(value)` represents `value`, while `Negative(value)` stores the
/// same non-zero residue and represents its additive inverse. For example,
/// with a modulus of 10, `Positive(7)` is 7 and `Negative(7)` is -3.
pub enum Signed<T: NonZeroModulusRepr> {
    /// A non-zero positive residue.
    Positive(NonZero<T>),
    /// The zero residue.
    Zero,
    /// A non-zero negative residue. The stored value is not negated; it is the
    /// original residue whose additive inverse is represented.
    Negative(NonZero<T>),
}

impl<T: const NonZeroModulusRepr> Signed<T> {
    /// Creates a signed residue from a value and a sign.
    ///
    /// `sign = true` selects [`Signed::Positive`] and `sign = false` selects
    /// [`Signed::Negative`]. A zero value always produces [`Signed::Zero`].
    #[inline(always)]
    pub const fn new(value: T, sign: bool) -> Self
    where
        T::__NonZeroInner: Copy,
    {
        match NonZero::new(value) {
            Some(value) if sign => Self::Positive(value),
            Some(value) => Self::Negative(value),
            None => Self::Zero,
        }
    }
}
