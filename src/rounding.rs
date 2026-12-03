//! Rounding modes for floating-point values.

/// A rounding mode for floating-point type `T`.
pub const trait RoundMode<T> {
    /// Rounds `value` according to this mode.
    fn round(value: T) -> T;
}

/// Rounds toward negative infinity.
pub struct Floor;

/// Rounds toward positive infinity.
pub struct Ceil;

/// Rounds to the nearest integer, with ties away from zero.
pub struct Round;

/// Rounds toward zero.
pub struct Trunc;

/// Rounds to the nearest integer, with ties to the even integer.
pub struct RoundTiesEven;

const impl RoundMode<f64> for Floor {
    #[inline(always)]
    fn round(value: f64) -> f64 {
        #[cfg(feature = "std")]
        {
            value.floor()
        }
        #[cfg(not(feature = "std"))]
        {
            floor_f64(value)
        }
    }
}

const impl RoundMode<f64> for Ceil {
    #[inline(always)]
    fn round(value: f64) -> f64 {
        #[cfg(feature = "std")]
        {
            value.ceil()
        }
        #[cfg(not(feature = "std"))]
        {
            ceil_f64(value)
        }
    }
}

const impl RoundMode<f64> for Round {
    #[inline(always)]
    fn round(value: f64) -> f64 {
        #[cfg(feature = "std")]
        {
            value.round()
        }
        #[cfg(not(feature = "std"))]
        {
            round_f64(value)
        }
    }
}

const impl RoundMode<f64> for Trunc {
    #[inline(always)]
    fn round(value: f64) -> f64 {
        #[cfg(feature = "std")]
        {
            value.trunc()
        }
        #[cfg(not(feature = "std"))]
        {
            trunc_f64(value)
        }
    }
}

const impl RoundMode<f64> for RoundTiesEven {
    #[inline(always)]
    fn round(value: f64) -> f64 {
        #[cfg(feature = "std")]
        {
            value.round_ties_even()
        }
        #[cfg(not(feature = "std"))]
        {
            round_ties_even_f64(value)
        }
    }
}

const impl RoundMode<f32> for Floor {
    #[inline(always)]
    fn round(value: f32) -> f32 {
        #[cfg(feature = "std")]
        {
            value.floor()
        }
        #[cfg(not(feature = "std"))]
        {
            floor_f64(value as f64) as f32
        }
    }
}

const impl RoundMode<f32> for Ceil {
    #[inline(always)]
    fn round(value: f32) -> f32 {
        #[cfg(feature = "std")]
        {
            value.ceil()
        }
        #[cfg(not(feature = "std"))]
        {
            ceil_f64(value as f64) as f32
        }
    }
}

const impl RoundMode<f32> for Round {
    #[inline(always)]
    fn round(value: f32) -> f32 {
        #[cfg(feature = "std")]
        {
            value.round()
        }
        #[cfg(not(feature = "std"))]
        {
            round_f64(value as f64) as f32
        }
    }
}

const impl RoundMode<f32> for Trunc {
    #[inline(always)]
    fn round(value: f32) -> f32 {
        #[cfg(feature = "std")]
        {
            value.trunc()
        }
        #[cfg(not(feature = "std"))]
        {
            trunc_f64(value as f64) as f32
        }
    }
}

const impl RoundMode<f32> for RoundTiesEven {
    #[inline(always)]
    fn round(value: f32) -> f32 {
        #[cfg(feature = "std")]
        {
            value.round_ties_even()
        }
        #[cfg(not(feature = "std"))]
        {
            round_ties_even_f64(value as f64) as f32
        }
    }
}

#[cfg(not(feature = "std"))]
const fn floor_f64(value: f64) -> f64 {
    let bits = value.to_bits();
    let exponent = ((bits >> 52) & 0x7ff) as i32 - 1023;
    let fraction_mask = (1u64 << 52) - 1;

    if exponent < 0 {
        return if value < 0.0 { -1.0 } else { 0.0 };
    }
    if exponent >= 52 {
        return value;
    }

    let fraction = bits & fraction_mask;
    if fraction == 0 {
        return value;
    }

    let truncated = f64::from_bits(bits & !((1u64 << (52 - exponent)) - 1));
    if value < 0.0 {
        truncated - 1.0
    } else {
        truncated
    }
}

#[cfg(not(feature = "std"))]
const fn ceil_f64(value: f64) -> f64 {
    -floor_f64(-value)
}

#[cfg(not(feature = "std"))]
const fn round_f64(value: f64) -> f64 {
    if value < 0.0 {
        ceil_f64(value - 0.5)
    } else {
        floor_f64(value + 0.5)
    }
}

#[cfg(not(feature = "std"))]
const fn trunc_f64(value: f64) -> f64 {
    if value < 0.0 {
        ceil_f64(value)
    } else {
        floor_f64(value)
    }
}

#[cfg(not(feature = "std"))]
const fn round_ties_even_f64(value: f64) -> f64 {
    let floor = floor_f64(value);
    let fraction = value - floor;
    if fraction < 0.5 {
        floor
    } else if fraction > 0.5 {
        floor + 1.0
    } else if floor % 2.0 == 0.0 {
        floor
    } else {
        floor + 1.0
    }
}
