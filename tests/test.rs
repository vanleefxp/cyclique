#![feature(
    const_trait_impl,
    const_convert,
    const_ops,
    const_cmp,
    const_default,
    const_clone,
    derive_const,
    pattern_types,
    pattern_type_range_trait
)]
#![allow(internal_features)]

use assert_float_eq::assert_float_absolute_eq;
use std::{mem::size_of, num::NonZero};

use cyclique::rounding::{Ceil, Floor, Round, RoundTiesEven, Trunc};
use cyclique::{ModulusFromFloat, ModulusType, Signed, new_modulus_type};

new_modulus_type! {
    pub struct SmallNums(10);

    pub struct LargeNums(240);

    pub struct Exact(256);

    pub struct Greater(400);

    pub struct Huge(65537);

    pub struct Trivial(1);

    pub struct Pow2(128);

    pub struct Pow2Wide(1099511627776);

    pub struct Boundary16(65536);

    pub struct Boundary32(4294967296);

    pub struct Boundary64(18446744073709551616);

    pub struct Boundary128(0);

    pub struct BigOdd(18446744073709551617);

    pub struct BigEven(36893488147419103234);

    pub struct BigEvenLargeShift(255211775190703847597530955573826158592);

    pub struct BigPow2(1267650600228229401496703205376);

    pub struct MaxOdd(340282366920938463463374607431768211455);

    pub enum DayOfWeek { Sunday, #[default] Monday, Tuesday, Wednesday, Thursday, Friday, Saturday }

    pub enum Month { Jan, Feb, Mar, Apr, May, Jun, Jul, Aug, Sep, Oct, Nov, Dec }

    pub enum Unique { One }

    #[cyclique(mul_self = false, inverse = false)]
    pub struct AddOnly(7);

    #[cyclique(add_self = false, inverse = false)]
    pub struct MulOnly(7);

    #[cyclique(add_self = false, mul_self = false)]
    pub struct InverseOnly(7);

    pub struct Binary(2);

    #[cyclique(debug = false)]
    pub struct NoDebug(3);

    #[cyclique(display = false)]
    pub struct NoDisplay(3);
}

fn add_ref(a: u128, b: u128, modulus: u128) -> u128 {
    if modulus == 0 {
        return a.wrapping_add(b);
    }
    let (sum, carry) = a.overflowing_add(b);
    if carry || sum >= modulus {
        sum.wrapping_sub(modulus)
    } else {
        sum
    }
}

fn sub_ref(a: u128, b: u128, modulus: u128) -> u128 {
    if modulus == 0 {
        return a.wrapping_sub(b);
    }
    let (difference, borrow) = a.overflowing_sub(b);
    if borrow {
        difference.wrapping_add(modulus)
    } else {
        difference
    }
}

fn neg_ref(a: u128, modulus: u128) -> u128 {
    if modulus == 0 {
        a.wrapping_neg()
    } else if a == 0 {
        0
    } else {
        modulus - a
    }
}

fn mul_ref_slow(mut a: u128, mut b: u128, modulus: u128) -> u128 {
    if modulus == 0 {
        return a.wrapping_mul(b);
    }
    a %= modulus;
    let mut result = 0;
    while b > 0 {
        if b & 1 == 1 {
            result = add_ref(result, a, modulus);
        }
        a = add_ref(a, a, modulus);
        b >>= 1;
    }
    result
}

fn residue_unsigned(value: u128, modulus: u128) -> u128 {
    if modulus == 0 { value } else { value % modulus }
}

fn residue_signed(value: i128, modulus: u128) -> u128 {
    if modulus == 0 {
        return value as u128;
    }
    if value >= 0 {
        (value as u128) % modulus
    } else {
        let magnitude = value.unsigned_abs() % modulus;
        if magnitude == 0 {
            0
        } else {
            modulus - magnitude
        }
    }
}

macro_rules! check_self_ops {
    ($ty:ty, $n:expr) => {{
        let modulus: u128 = $n;
        let last = if modulus == 0 { u128::MAX } else { modulus - 1 };
        let values = [0u128, 1, 2, modulus / 2, last];
        for &a in &values {
            for &b in &values {
                let x = <$ty>::from(a);
                let y = <$ty>::from(b);
                let ax = (*x) as u128;
                let bx = (*y) as u128;
                assert_eq!((*(x + y)) as u128, add_ref(ax, bx, modulus));
                assert_eq!((*(x - y)) as u128, sub_ref(ax, bx, modulus));
                assert_eq!((*(x * y)) as u128, mul_ref_slow(ax, bx, modulus));
                assert_eq!((*(-x)) as u128, neg_ref(ax, modulus));

                let mut z = x;
                z += y;
                assert_eq!((*z) as u128, add_ref(ax, bx, modulus));
                let mut z = x;
                z -= y;
                assert_eq!((*z) as u128, sub_ref(ax, bx, modulus));
                let mut z = x;
                z *= y;
                assert_eq!((*z) as u128, mul_ref_slow(ax, bx, modulus));
            }
        }
    }};
}

macro_rules! check_unsigned_primitive {
    ($ty:ty, $n:expr, $p:ty, $vals:expr) => {{
        let modulus: u128 = $n;
        let last = if modulus == 0 { u128::MAX } else { modulus - 1 };
        for &a in &[0u128, 1, last] {
            for &rhs in $vals.iter() {
                let x = <$ty>::from(a);
                let ax = (*x) as u128;
                let bx = residue_unsigned(rhs as u128, modulus);
                assert_eq!((*(x + rhs)) as u128, add_ref(ax, bx, modulus));
                assert_eq!((*(x - rhs)) as u128, sub_ref(ax, bx, modulus));
                assert_eq!((*(x * rhs)) as u128, mul_ref_slow(ax, bx, modulus));

                let mut z = x;
                z += rhs;
                assert_eq!((*z) as u128, add_ref(ax, bx, modulus));
                let mut z = x;
                z -= rhs;
                assert_eq!((*z) as u128, sub_ref(ax, bx, modulus));
                let mut z = x;
                z *= rhs;
                assert_eq!((*z) as u128, mul_ref_slow(ax, bx, modulus));
            }
        }
    }};
}

macro_rules! check_signed_primitive {
    ($ty:ty, $n:expr, $p:ty, $vals:expr) => {{
        let modulus: u128 = $n;
        let last = if modulus == 0 { u128::MAX } else { modulus - 1 };
        for &a in &[0u128, 1, last] {
            for &rhs in $vals.iter() {
                let x = <$ty>::from(a);
                let ax = (*x) as u128;
                let bx = residue_signed(rhs as i128, modulus);
                assert_eq!((*(x + rhs)) as u128, add_ref(ax, bx, modulus));
                assert_eq!((*(x - rhs)) as u128, sub_ref(ax, bx, modulus));
                assert_eq!((*(x * rhs)) as u128, mul_ref_slow(ax, bx, modulus));

                let mut z = x;
                z += rhs;
                assert_eq!((*z) as u128, add_ref(ax, bx, modulus));
                let mut z = x;
                z -= rhs;
                assert_eq!((*z) as u128, sub_ref(ax, bx, modulus));
                let mut z = x;
                z *= rhs;
                assert_eq!((*z) as u128, mul_ref_slow(ax, bx, modulus));
            }
        }
    }};
}

macro_rules! check_all_primitives {
    ($ty:ty, $n:expr) => {{
        check_unsigned_primitive!($ty, $n, u8, [0u8, 1, 2, 127, 128, 255]);
        check_unsigned_primitive!($ty, $n, u16, [0u16, 1, 255, 256, u16::MAX]);
        check_unsigned_primitive!($ty, $n, u32, [0u32, 1, 65535, 65536, u32::MAX]);
        check_unsigned_primitive!($ty, $n, u64, [0u64, 1, u32::MAX as u64, u64::MAX]);
        check_unsigned_primitive!($ty, $n, u128, [0u128, 1, u64::MAX as u128, u128::MAX]);
        check_unsigned_primitive!($ty, $n, usize, [0usize, 1, usize::MAX]);
        check_signed_primitive!($ty, $n, i8, [i8::MIN, -2, -1, 0, 1, 2, i8::MAX]);
        check_signed_primitive!($ty, $n, i16, [i16::MIN, -1, 0, 1, i16::MAX]);
        check_signed_primitive!($ty, $n, i32, [i32::MIN, -1, 0, 1, i32::MAX]);
        check_signed_primitive!($ty, $n, i64, [i64::MIN, -1, 0, 1, i64::MAX]);
        check_signed_primitive!($ty, $n, i128, [i128::MIN, -1, 0, 1, i128::MAX]);
        check_signed_primitive!($ty, $n, isize, [isize::MIN, -1, 0, 1, isize::MAX]);
    }};
}

macro_rules! check_type {
    ($ty:ty, $n:expr) => {{
        check_self_ops!($ty, $n);
        check_all_primitives!($ty, $n);
    }};
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn next_u128(&mut self) -> u128 {
        ((self.next() as u128) << 64) | self.next() as u128
    }

    fn below(&mut self, modulus: u128) -> u128 {
        if modulus == 0 {
            self.next_u128()
        } else {
            self.next_u128() % modulus
        }
    }
}

macro_rules! check_random {
    ($ty:ty, $n:expr, $iterations:expr) => {{
        let modulus: u128 = $n;
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        for _ in 0..$iterations {
            let a = rng.below(modulus);
            let b = rng.below(modulus);
            let x = <$ty>::from(a);
            let y = <$ty>::from(b);
            let ax = (*x) as u128;
            let bx = (*y) as u128;
            assert_eq!((*(x + y)) as u128, add_ref(ax, bx, modulus));
            assert_eq!((*(x - y)) as u128, sub_ref(ax, bx, modulus));
            assert_eq!((*(x * y)) as u128, mul_ref_slow(ax, bx, modulus));
            assert_eq!((*(-x)) as u128, neg_ref(ax, modulus));
        }
    }};
}

#[test]
fn test_size_of() {
    assert_eq!(size_of::<SmallNums>(), 1);
    assert_eq!(size_of::<LargeNums>(), 1);
    assert_eq!(size_of::<Option<SmallNums>>(), 1);
    assert_eq!(size_of::<Option<LargeNums>>(), 1);
    assert_eq!(size_of::<Exact>(), 1);
    assert_eq!(size_of::<Option<Exact>>(), 2);
    assert_eq!(size_of::<Greater>(), 2);
    assert_eq!(size_of::<Trivial>(), 0);
    assert_eq!(size_of::<Unique>(), 0);
    assert_eq!(size_of::<Huge>(), 4);
}

#[test]
fn test_add() {
    assert_eq!(SmallNums::_1 + SmallNums::_2, SmallNums::_3);
    assert_eq!(SmallNums::_3 + SmallNums::_8, SmallNums::_1);
    assert_eq!(LargeNums::_140 + LargeNums::_150, LargeNums::_50);
    assert_eq!(Exact::new(255) + Exact::new(2), Exact::new(1));
}

#[test]
fn test_sub_mul_neg() {
    assert_eq!(SmallNums::_1 - SmallNums::_2, SmallNums::_9);
    assert_eq!(SmallNums::_2 - SmallNums::_9, SmallNums::_3);
    assert_eq!(SmallNums::_3 * SmallNums::_7, SmallNums::_1);
    assert_eq!(-SmallNums::_0, SmallNums::_0);
    assert_eq!(-SmallNums::_3, SmallNums::_7);
    assert_eq!(Exact::new(200) * Exact::new(2), Exact::new(144));
}

#[test]
fn test_primitive_ops() {
    assert_eq!(SmallNums::_1 + 2u8, SmallNums::_3);
    assert_eq!(SmallNums::_1 + 12u8, SmallNums::_3);
    assert_eq!(SmallNums::_1 - 2i8, SmallNums::_9);
    assert_eq!(SmallNums::_3 * -1i32, SmallNums::_7);
    assert_eq!(SmallNums::_3 * 10u128, SmallNums::_0);
    assert_eq!(SmallNums::_3 * -10i128, SmallNums::_0);
    assert_eq!(SmallNums::_3 + 5usize, SmallNums::_8);
    assert_eq!(SmallNums::_3 - 5isize, SmallNums::_8);
    assert_eq!(-SmallNums::_3 + 2i8, SmallNums::_9);
}

#[test]
fn test_self_operation_configuration() {
    assert_eq!(AddOnly::_3 + AddOnly::_4, AddOnly::_0);
    assert_eq!(MulOnly::_3 * MulOnly::_4, MulOnly::_5);
}

#[test]
fn test_recip() {
    assert_eq!(
        InverseOnly::_1.recip().map(|v| v.get()),
        Some(InverseOnly::_1)
    );
    assert_eq!(
        InverseOnly::_2.recip().map(|v| v.get()),
        Some(InverseOnly::_4)
    );
    assert_eq!(
        InverseOnly::_3.recip().map(|v| v.get()),
        Some(InverseOnly::_5)
    );
    assert_eq!(
        InverseOnly::_4.recip().map(|v| v.get()),
        Some(InverseOnly::_2)
    );
    assert_eq!(
        InverseOnly::_5.recip().map(|v| v.get()),
        Some(InverseOnly::_3)
    );
    assert_eq!(
        InverseOnly::_6.recip().map(|v| v.get()),
        Some(InverseOnly::_6)
    );
    assert!(InverseOnly::_0.recip().is_none());

    assert_eq!(Binary::_1.recip().map(|v| v.get()), Some(Binary::_1));
    assert!(Binary::_0.recip().is_none());

    // The default configuration generates inverses for prime moduli.
    assert_eq!(
        DayOfWeek::Tuesday.recip().map(|v| v.get()),
        Some(DayOfWeek::Thursday)
    );
    assert!(DayOfWeek::Sunday.recip().is_none());
}

#[test]
fn test_nonzero_modulus_type() {
    let nonboundary = cyclique::NonZero::<SmallNums>::new(SmallNums::_3).unwrap();
    assert_eq!(nonboundary.get(), SmallNums::_3);
    assert!(cyclique::NonZero::<SmallNums>::new(SmallNums::_0).is_none());
    assert_eq!(
        size_of::<Option<cyclique::NonZero<SmallNums>>>(),
        size_of::<SmallNums>()
    );

    let unchecked = unsafe { cyclique::NonZero::<SmallNums>::new_unchecked(SmallNums::_5) };
    assert_eq!(unchecked.get(), SmallNums::_5);

    let boundary = cyclique::NonZero::<Exact>::new(Exact::new(255)).unwrap();
    assert_eq!(boundary.get(), Exact::new(255));
    assert!(cyclique::NonZero::<Exact>::new(Exact::new(0)).is_none());
    assert_eq!(
        size_of::<Option<cyclique::NonZero<Exact>>>(),
        size_of::<Exact>()
    );

    assert!(cyclique::NonZero::<Unique>::new(Unique::default()).is_none());
    assert_eq!(
        size_of::<Option<cyclique::NonZero<Unique>>>(),
        size_of::<Unique>()
    );

    let day = cyclique::NonZero::<DayOfWeek>::new(DayOfWeek::Tuesday).unwrap();
    assert_eq!(day.get(), DayOfWeek::Tuesday);
}

#[test]
fn test_arbitrary_recip() {
    assert_eq!(SmallNums::_3.recip().map(|v| v.get()), Some(SmallNums::_7));
    assert!(SmallNums::_2.recip().is_none());
    assert!(SmallNums::_5.recip().is_none());
    assert!(SmallNums::_0.recip().is_none());

    assert_eq!(
        Exact::new(3).recip().map(|v| v.get()),
        Some(Exact::new(171))
    );
    assert!(Exact::new(2).recip().is_none());
    assert!(Exact::new(0).recip().is_none());

    let nonboundary = cyclique::NonZero::<SmallNums>::new(SmallNums::_3).unwrap();
    assert_eq!(nonboundary.recip().map(|v| v.get()), Some(SmallNums::_7));

    let boundary = cyclique::NonZero::<Exact>::new(Exact::new(3)).unwrap();
    assert_eq!(boundary.recip().map(|v| v.get()), Some(Exact::new(171)));

    assert!(Unique::default().recip().is_none());
}

#[test]
fn test_nonzero_operators() {
    let two = cyclique::NonZero::<SmallNums>::new(SmallNums::_2).unwrap();
    let three = cyclique::NonZero::<SmallNums>::new(SmallNums::_3).unwrap();

    assert_eq!(two + three, SmallNums::_5);
    assert_eq!(two + SmallNums::_3, SmallNums::_5);
    assert_eq!(SmallNums::_2 + three, SmallNums::_5);

    assert_eq!(two - three, SmallNums::_9);
    assert_eq!(two - SmallNums::_3, SmallNums::_9);
    assert_eq!(SmallNums::_2 - three, SmallNums::_9);

    assert_eq!((-two).get(), SmallNums::_8);

    let boundary_two = cyclique::NonZero::<Exact>::new(Exact::new(2)).unwrap();
    let boundary_three = cyclique::NonZero::<Exact>::new(Exact::new(3)).unwrap();
    assert_eq!(boundary_two + boundary_three, Exact::new(5));
    assert_eq!(boundary_two - boundary_three, Exact::new(255));
    assert_eq!(Exact::new(2) + boundary_three, Exact::new(5));
    assert_eq!(Exact::new(2) - boundary_three, Exact::new(255));
    assert_eq!((-boundary_two).get(), Exact::new(254));
}

const fn small_nonzero(value: SmallNums) -> cyclique::NonZero<SmallNums> {
    match cyclique::NonZero::new(value) {
        Some(value) => value,
        None => panic!("zero has no NonZero representation"),
    }
}

const fn day_nonzero(value: DayOfWeek) -> cyclique::NonZero<DayOfWeek> {
    match cyclique::NonZero::new(value) {
        Some(value) => value,
        None => panic!("zero has no NonZero representation"),
    }
}

const SMALL_ADD: SmallNums = small_nonzero(SmallNums::_2) + small_nonzero(SmallNums::_3);
const SMALL_MIXED_ADD: SmallNums = small_nonzero(SmallNums::_2) + SmallNums::_3;
const SMALL_REVERSE_ADD: SmallNums = SmallNums::_2 + small_nonzero(SmallNums::_3);
const SMALL_MUL: SmallNums = small_nonzero(SmallNums::_2) * small_nonzero(SmallNums::_5);
const SMALL_NEG: cyclique::NonZero<SmallNums> = -small_nonzero(SmallNums::_2);
const DAY_MUL: cyclique::NonZero<DayOfWeek> =
    day_nonzero(DayOfWeek::Tuesday) * day_nonzero(DayOfWeek::Wednesday);
const DAY_DIV: cyclique::NonZero<DayOfWeek> =
    day_nonzero(DayOfWeek::Saturday) / day_nonzero(DayOfWeek::Wednesday);
const DAY_MIXED_DIV: DayOfWeek = DayOfWeek::Saturday / day_nonzero(DayOfWeek::Wednesday);

#[test]
fn test_nonzero_operators_are_const() {
    assert_eq!(SMALL_ADD, SmallNums::_5);
    assert_eq!(SMALL_MIXED_ADD, SmallNums::_5);
    assert_eq!(SMALL_REVERSE_ADD, SmallNums::_5);
    assert_eq!(SMALL_MUL, SmallNums::_0);
    assert_eq!(SMALL_NEG.get(), SmallNums::_8);
    assert_eq!(DAY_MUL.get(), DayOfWeek::Saturday);
    assert_eq!(DAY_DIV.get(), DayOfWeek::Tuesday);
    assert_eq!(DAY_MIXED_DIV, DayOfWeek::Tuesday);
}

#[test]
fn test_nonzero_division() {
    let six = cyclique::NonZero::<DayOfWeek>::new(DayOfWeek::Saturday).unwrap();
    let three = cyclique::NonZero::<DayOfWeek>::new(DayOfWeek::Wednesday).unwrap();

    assert_eq!((six / three).get(), DayOfWeek::Tuesday);
    assert_eq!(DayOfWeek::Saturday / three, DayOfWeek::Tuesday);
}

#[test]
fn test_nonzero_multiplication() {
    let two = cyclique::NonZero::<SmallNums>::new(SmallNums::_2).unwrap();
    let five = cyclique::NonZero::<SmallNums>::new(SmallNums::_5).unwrap();
    let three = cyclique::NonZero::<SmallNums>::new(SmallNums::_3).unwrap();

    assert_eq!(two * three, SmallNums::_6);
    assert_eq!(two * five, SmallNums::_0);
    assert_eq!(two * SmallNums::_3, SmallNums::_6);
    assert_eq!(SmallNums::_2 * three, SmallNums::_6);

    let prime_two = cyclique::NonZero::<DayOfWeek>::new(DayOfWeek::Tuesday).unwrap();
    let prime_three = cyclique::NonZero::<DayOfWeek>::new(DayOfWeek::Wednesday).unwrap();
    assert_eq!((prime_two * prime_three).get(), DayOfWeek::Saturday);

    let boundary_two = cyclique::NonZero::<Exact>::new(Exact::new(2)).unwrap();
    let boundary_three = cyclique::NonZero::<Exact>::new(Exact::new(3)).unwrap();
    assert_eq!(boundary_two * boundary_three, Exact::new(6));
    assert_eq!(Exact::new(2) * boundary_three, Exact::new(6));
}

#[test]
fn test_nonzero_ops() {
    let value = NonZero::new(3u8).unwrap();

    assert_eq!(SmallNums::_2 + value, SmallNums::_5);
    assert_eq!(SmallNums::_2 - value, SmallNums::_9);
    assert_eq!(SmallNums::_2 * value, SmallNums::_6);
    assert_eq!(SmallNums::from(value), SmallNums::_3);
    assert_eq!(SmallNums::from(13u8), SmallNums::_3);

    let signed = NonZero::new(3i16).unwrap();
    assert_eq!(SmallNums::_2 + signed, SmallNums::_5);
    assert_eq!(SmallNums::_2 - signed, SmallNums::_9);

    let wide = NonZero::new(3u128).unwrap();
    assert_eq!(SmallNums::_2 + wide, SmallNums::_5);
    assert_eq!(SmallNums::_2 - wide, SmallNums::_9);

    let mut assigned = SmallNums::_2;
    assigned += value;
    assert_eq!(assigned, SmallNums::_5);
    assigned -= value;
    assert_eq!(assigned, SmallNums::_2);
    assigned *= value;
    assert_eq!(assigned, SmallNums::_6);

    let mut boundary = Exact::new(2);
    boundary += value;
    assert_eq!(boundary, Exact::new(5));
    boundary -= value;
    assert_eq!(boundary, Exact::new(2));
    boundary *= value;
    assert_eq!(boundary, Exact::new(6));
    assert_eq!(Exact::from(255u8), Exact::new(255));

    let mut zst = Unique::default();
    zst += value;
    zst -= value;
    zst *= value;
    assert_eq!(zst, Unique::default());
}

#[test]
fn test_debug() {
    assert_eq!(format!("{:?}", SmallNums::_1), "SmallNums(1)");
    assert_eq!(format!("{:?}", LargeNums::_100), "LargeNums(100)");
    assert_eq!(format!("{:?}", Exact::new(100)), "Exact(100)");
    assert_eq!(format!("{:?}", DayOfWeek::Monday), "DayOfWeek::Monday");
    assert_eq!(format!("{:?}", Unique::default()), "Unique::One");
}


#[test]
fn test_nonzero_without_inverse() {
    let value = cyclique::NonZero::new(AddOnly::_3).unwrap();
    assert_eq!(value.get(), AddOnly::_3);
    let value = cyclique::NonZero::new(MulOnly::_3).unwrap();
    assert_eq!(value.get(), MulOnly::_3);

    let signed = Signed::new(AddOnly::_3, false);
    assert!(matches!(signed, Signed::Negative(_)));
}

#[test]
fn test_quotient_methods() {
    let (quotient, residue) = SmallNums::_9.add_with_quotient::<u8, SmallNums>(SmallNums::_9);
    assert_eq!((quotient, residue), (1, SmallNums::_8));
    assert_eq!(QUOTIENT_ADD, (1, SmallNums::_8));

    let (quotient, residue) = SmallNums::_3.sub_with_quotient::<i8, SmallNums>(SmallNums::_7);
    assert_eq!((quotient, residue), (-1, SmallNums::_6));

    let (quotient, residue) = SmallNums::_9.mul_with_quotient::<u8, SmallNums>(SmallNums::_9);
    assert_eq!((quotient, residue), (8, SmallNums::_1));

    let (quotient, residue) = Exact::new(200).add_with_quotient::<u8, Exact>(Exact::new(100));
    assert_eq!((quotient, residue), (1, Exact::new(44)));

    let (quotient, residue) = Exact::new(3).sub_with_quotient::<i8, Exact>(Exact::new(7));
    assert_eq!((quotient, residue), (-1, Exact::new(252)));

    let (quotient, residue) = Exact::new(200).mul_with_quotient::<u16, Exact>(Exact::new(100));
    assert_eq!((quotient, residue), (78, Exact::new(32)));

    let (quotient, residue) = Unique::default().add_with_quotient::<u8, Unique>(Unique::default());
    assert_eq!((quotient, residue), (0, Unique::default()));
    let (quotient, residue) = Unique::default().mul_with_quotient::<u8, Unique>(Unique::default());
    assert_eq!((quotient, residue), (0, Unique::default()));

    let max = Boundary128::from(u128::MAX);
    let (quotient, residue) = max.add_with_quotient::<u8, Boundary128>(max);
    assert_eq!((quotient, residue), (1, Boundary128::from(u128::MAX - 1)));

    let (quotient, residue) = max.mul_with_quotient::<u128, Boundary128>(max);
    assert_eq!((quotient, residue), (u128::MAX - 1, Boundary128::from(1u8)));

    let large = MaxOdd::from(1u128 << 100);
    let (quotient, residue) = large.mul_with_quotient::<u128, MaxOdd>(large);
    assert_eq!(residue, MaxOdd::from(1u128 << 72));
    assert_eq!(quotient, 1u128 << 72);
}

const QUOTIENT_ADD: (u8, SmallNums) = SmallNums::_9.add_with_quotient::<u8, SmallNums>(SmallNums::_9);

const MIXED_SUB_QUOTIENT: (i8, SmallNums) = SmallNums::_3.sub_with_quotient::<i8, u8>(7u8);

#[test]
fn test_mixed_quotient_methods() {
    // Small modulus, unsigned and signed operands. The quotient is always the
    // floor quotient of the exact integer operation relative to the modulus.
    assert_eq!(
        SmallNums::_9.add_with_quotient::<u8, u8>(7u8),
        (1, SmallNums::_6)
    );
    assert_eq!(
        SmallNums::_3.add_with_quotient::<i8, i8>(-12),
        (-1, SmallNums::_1)
    );
    assert_eq!(
        SmallNums::_3.sub_with_quotient::<i8, u8>(7u8),
        (-1, SmallNums::_6)
    );
    assert_eq!(
        SmallNums::_2.sub_with_quotient::<i8, i8>(25),
        (-3, SmallNums::_7)
    );
    assert_eq!(
        SmallNums::_3.sub_with_quotient::<i8, i8>(-7),
        (1, SmallNums::_0)
    );
    assert_eq!(
        SmallNums::_9.mul_with_quotient::<u8, u8>(9u8),
        (8, SmallNums::_1)
    );
    assert_eq!(
        SmallNums::_3.mul_with_quotient::<i8, i8>(-7),
        (-3, SmallNums::_9)
    );

    // Narrow working types must still cover full primitive operand ranges.
    assert_eq!(
        SmallNums::_9.add_with_quotient::<u8, u8>(255u8),
        (26, SmallNums::_4)
    );
    assert_eq!(
        SmallNums::_9.add_with_quotient::<i8, i8>(i8::MIN),
        (-12, SmallNums::_1)
    );
    assert_eq!(
        SmallNums::_0.sub_with_quotient::<i8, u8>(255u8),
        (-26, SmallNums::_5)
    );
    assert_eq!(
        SmallNums::_9.mul_with_quotient::<u16, u8>(255u8),
        (229, SmallNums::_5)
    );
    assert_eq!(
        SmallNums::_9.mul_with_quotient::<i8, i8>(i8::MIN),
        (-116, SmallNums::_8)
    );

    // The quotient type and the operand type are both inferred when omitted.
    let inferred: (i8, SmallNums) = SmallNums::_2.sub_with_quotient(25i8);
    assert_eq!(inferred, (-3, SmallNums::_7));

    // Boundary modulus 256.
    assert_eq!(
        Exact::new(200).add_with_quotient::<u16, u16>(100),
        (1, Exact::new(44))
    );
    assert_eq!(
        Exact::new(3).sub_with_quotient::<i8, u8>(7u8),
        (-1, Exact::new(252))
    );
    assert_eq!(
        Exact::new(0).sub_with_quotient::<i16, i16>(-300),
        (1, Exact::new(44))
    );
    assert_eq!(
        Exact::new(200).mul_with_quotient::<i16, i16>(-3),
        (-3, Exact::new(168))
    );

    // Zero-sized modulus: the residue is always zero, so the quotient is the
    // raw operand (or its negation for subtraction).
    assert_eq!(
        Unique::default().add_with_quotient::<i16, u8>(200u8),
        (200, Unique::default())
    );
    assert_eq!(
        Unique::default().add_with_quotient::<i16, i8>(-5),
        (-5, Unique::default())
    );
    assert_eq!(
        Unique::default().sub_with_quotient::<i16, u8>(7u8),
        (-7, Unique::default())
    );
    assert_eq!(
        Unique::default().sub_with_quotient::<i16, i8>(-128),
        (128, Unique::default())
    );
    assert_eq!(
        Unique::default().mul_with_quotient::<u8, u8>(200u8),
        (0, Unique::default())
    );

    // Boundary modulus 2^128.
    assert_eq!(
        Boundary128::from(u128::MAX).add_with_quotient::<u8, u128>(u128::MAX),
        (1, Boundary128::from(u128::MAX - 1))
    );
    assert_eq!(
        Boundary128::from(0u8).add_with_quotient::<i8, i128>(i128::MIN),
        (-1, Boundary128::from(1u128 << 127))
    );
    assert_eq!(
        Boundary128::from(u128::MAX).add_with_quotient::<i8, i128>(i128::MIN),
        (0, Boundary128::from((1u128 << 127) - 1))
    );
    assert_eq!(
        Boundary128::from(u128::MAX).sub_with_quotient::<i8, i128>(i128::MIN),
        (1, Boundary128::from((1u128 << 127) - 1))
    );
    assert_eq!(
        Boundary128::from(u128::MAX).mul_with_quotient::<u128, u128>(2u128),
        (1, Boundary128::from(u128::MAX - 1))
    );
    assert_eq!(
        Boundary128::from(u128::MAX).mul_with_quotient::<i16, i16>(-3),
        (-3, Boundary128::from(3u8))
    );

    // Non-boundary modulus 2^128 - 1.
    assert_eq!(
        MaxOdd::from(0u8).add_with_quotient::<u8, u128>(u128::MAX),
        (1, MaxOdd::from(0u8))
    );
    assert_eq!(
        MaxOdd::from(u128::MAX - 1).add_with_quotient::<i8, i128>(-1),
        (0, MaxOdd::from(u128::MAX - 2))
    );
    assert_eq!(
        MaxOdd::from(1u8).sub_with_quotient::<i8, u128>(u128::MAX),
        (-1, MaxOdd::from(1u8))
    );
    assert_eq!(
        MaxOdd::from(1u128 << 100).mul_with_quotient::<u128, u128>(1u128 << 100),
        (1u128 << 72, MaxOdd::from(1u128 << 72))
    );
    assert_eq!(
        MaxOdd::from(u128::MAX - 1).mul_with_quotient::<i8, i8>(-2),
        (-2, MaxOdd::from(2u8))
    );

    // `usize` and `isize` use conservative 64-bit compile-time bounds.
    assert_eq!(
        SmallNums::_9.add_with_quotient::<u64, usize>(1usize),
        (1, SmallNums::_0)
    );
    assert_eq!(
        SmallNums::_1.sub_with_quotient::<i64, isize>(-9isize),
        (1, SmallNums::_0)
    );

    assert_eq!(MIXED_SUB_QUOTIENT, (-1, SmallNums::_6));
}


#[test]
fn test_signed_constructor() {
    match Signed::new(SmallNums::_7, true) {
        Signed::Positive(value) => assert_eq!(value.get(), SmallNums::_7),
        _ => panic!("expected Positive"),
    }

    match Signed::new(SmallNums::_7, false) {
        Signed::Negative(value) => {
            assert_eq!(value.get(), SmallNums::_7);
            assert_eq!(-value.get(), SmallNums::_3);
        }
        _ => panic!("expected Negative"),
    }

    assert!(matches!(
        Signed::new(SmallNums::_0, true),
        Signed::Zero
    ));
    assert!(matches!(
        Signed::new(SmallNums::_0, false),
        Signed::Zero
    ));
    assert!(matches!(
        Signed::new(Unique::default(), true),
        Signed::Zero
    ));
}

#[test]
fn test_display() {
    assert_eq!(format!("{}", SmallNums::_1), "1");
    assert_eq!(format!("{}", LargeNums::_100), "100");
    assert_eq!(format!("{}", Exact::new(100)), "100");
    assert_eq!(format!("{}", DayOfWeek::Monday), "Monday");
    assert_eq!(format!("{}", Unique::default()), "One");

    assert_eq!(format!("{}", NoDebug::_1), "1");
    assert_eq!(format!("{:?}", NoDisplay::_1), "NoDisplay(1)");
}



#[cfg(feature = "num")]
#[test]
fn test_num_traits() {
    use num_traits::{ConstOne, ConstZero, One, Zero};

    assert_eq!(SmallNums::zero(), SmallNums::_0);
    assert_eq!(<SmallNums as ConstZero>::ZERO, SmallNums::_0);
    assert_eq!(<SmallNums as ConstOne>::ONE, SmallNums::_1);
    assert_eq!(SmallNums::one(), SmallNums::_1);
    assert!(SmallNums::_0.is_zero());
    assert!(!SmallNums::_1.is_zero());

    assert_eq!(Exact::zero(), Exact::new(0));
    assert_eq!(Exact::one(), Exact::new(1));

    assert_eq!(Unique::zero(), Unique::default());
    assert_eq!(Unique::one(), Unique::default());
    assert!(Unique::default().is_zero());
}

#[test]
fn test_zst_deref() {
    let unique = Unique::default();
    assert_eq!(*unique, ());
    assert_eq!(*Trivial, ());

    let value: &() = &unique;
    assert_eq!(*value, ());
}

#[test]
fn test_zst_ops() {
    let z = Unique::default();
    assert_eq!(z + z, z);
    assert_eq!(z - z, z);
    assert_eq!(z * z, z);
    assert_eq!(-z, z);
    assert_eq!(z + 123u8, z);
    assert_eq!(z - 123i8, z);
    assert_eq!(z * -123i128, z);
    assert_eq!(z * NonZero::new(7u16).unwrap(), z);

    let mut assigned = z;
    assigned += z;
    assigned -= z;
    assigned *= z;
    assigned += 1usize;
    assert_eq!(assigned, z);

    assert_eq!(Trivial::from(99u8), Trivial);
}

fn add_all_primitive_integers<T: ModulusType>(value: T) -> T {
    value + 1u8 + 1u16 + 1u32 + 1u64 + 1u128 + 1usize + 1i8 + 1i16 + 1i32 + 1i64 + 1i128 + 1isize
}

fn sub_all_primitive_integers<T: ModulusType>(value: T) -> T {
    value - 1u8 - 1u16 - 1u32 - 1u64 - 1u128 - 1usize - 1i8 - 1i16 - 1i32 - 1i64 - 1i128 - 1isize
}

fn mul_all_primitive_integers<T: ModulusType>(value: T) -> T {
    value * 1u8 * 1u16 * 1u32 * 1u64 * 1u128 * 1usize * 1i8 * 1i16 * 1i32 * 1i64 * 1i128 * 1isize
}

fn negate_modulus<T: ModulusType>(value: T) -> T {
    -value
}

fn add_assign_all_primitive_integers<T: ModulusType>(mut value: T) -> T {
    value += 1u8;
    value += 1u16;
    value += 1u32;
    value += 1u64;
    value += 1u128;
    value += 1usize;
    value += 1i8;
    value += 1i16;
    value += 1i32;
    value += 1i64;
    value += 1i128;
    value += 1isize;
    value
}

fn sub_assign_all_primitive_integers<T: ModulusType>(mut value: T) -> T {
    value -= 1u8;
    value -= 1u16;
    value -= 1u32;
    value -= 1u64;
    value -= 1u128;
    value -= 1usize;
    value -= 1i8;
    value -= 1i16;
    value -= 1i32;
    value -= 1i64;
    value -= 1i128;
    value -= 1isize;
    value
}

fn mul_assign_all_primitive_integers<T: ModulusType>(mut value: T) -> T {
    value *= 1u8;
    value *= 1u16;
    value *= 1u32;
    value *= 1u64;
    value *= 1u128;
    value *= 1usize;
    value *= 1i8;
    value *= 1i16;
    value *= 1i32;
    value *= 1i64;
    value *= 1i128;
    value *= 1isize;
    value
}

#[test]
fn test_float_constructors() {
    assert_eq!(SmallNums::from_float::<Ceil>(2.1), SmallNums::_3);
    assert_eq!(SmallNums::from_float::<Floor>(2.9), SmallNums::_2);
    assert_eq!(SmallNums::from_float::<Round>(2.4), SmallNums::_2);
    assert_eq!(SmallNums::from_float::<Round>(2.5), SmallNums::_3);
    assert_eq!(SmallNums::from_float::<Trunc>(2.9), SmallNums::_2);
    assert_eq!(SmallNums::from_float::<Trunc>(-2.9), SmallNums::_8);
    assert_eq!(SmallNums::from_float::<Trunc>(2.9f32), SmallNums::_2);
    assert_eq!(SmallNums::from_float::<RoundTiesEven>(2.5), SmallNums::_2);
    assert_eq!(SmallNums::from_float::<RoundTiesEven>(3.5), SmallNums::_4);
    assert_eq!(SmallNums::from_float::<RoundTiesEven>(-2.5), SmallNums::_8);
    assert_eq!(SmallNums::from_float::<RoundTiesEven>(3.5f32), SmallNums::_4);

    assert_eq!(SmallNums::from_float::<Ceil>(2.1f32), SmallNums::_3);
    assert_eq!(SmallNums::from_float::<Floor>(2.9f32), SmallNums::_2);
    assert_eq!(SmallNums::from_float::<Round>(2.5f32), SmallNums::_3);

    assert_eq!(SmallNums::from_float::<Ceil>(-2.1), SmallNums::_8);
    assert_eq!(SmallNums::from_float::<Floor>(-2.1), SmallNums::_7);
    assert_eq!(SmallNums::from_float::<Round>(-2.5), SmallNums::_7);

    assert_eq!(SmallNums::from_ratio::<Ceil>(0.25), SmallNums::_3);
    assert_eq!(SmallNums::from_ratio::<Floor>(0.25), SmallNums::_2);
    assert_eq!(SmallNums::from_ratio::<Round>(0.25), SmallNums::_3);
    assert_eq!(SmallNums::from_ratio::<Round>(0.25f32), SmallNums::_3);
    assert_eq!(SmallNums::from_ratio::<Trunc>(0.25), SmallNums::_2);
    assert_eq!(
        SmallNums::from_ratio::<RoundTiesEven>(0.25),
        SmallNums::_2
    );

    assert_eq!(Exact::from_float::<Round>(2.5), Exact::new(3));
    assert_eq!(Exact::from_ratio::<Round>(0.5), Exact::new(128));
    assert_eq!(Unique::from_float::<Ceil>(0.1), Unique::default());
}

#[test]
fn test_modulus_type_assigns_every_primitive_integer() {
    assert_eq!(
        add_assign_all_primitive_integers(SmallNums::_0),
        SmallNums::_2
    );
    assert_eq!(
        add_assign_all_primitive_integers(Exact::new(0)),
        Exact::new(12)
    );

    assert_eq!(
        sub_assign_all_primitive_integers(SmallNums::_5),
        SmallNums::_3
    );
    assert_eq!(
        sub_assign_all_primitive_integers(Exact::new(5)),
        Exact::new(249)
    );

    assert_eq!(
        mul_assign_all_primitive_integers(SmallNums::_7),
        SmallNums::_7
    );
    assert_eq!(
        mul_assign_all_primitive_integers(Exact::new(7)),
        Exact::new(7)
    );

    assert_eq!(
        add_assign_all_primitive_integers(Unique::default()),
        Unique::default()
    );
    assert_eq!(
        sub_assign_all_primitive_integers(Unique::default()),
        Unique::default()
    );
    assert_eq!(
        mul_assign_all_primitive_integers(Unique::default()),
        Unique::default()
    );
}

#[test]
fn test_modulus_type_subtracts_multiplies_and_negates() {
    assert_eq!(sub_all_primitive_integers(SmallNums::_5), SmallNums::_3);
    assert_eq!(sub_all_primitive_integers(Exact::new(5)), Exact::new(249));
    assert_eq!(
        sub_all_primitive_integers(Unique::default()),
        Unique::default()
    );

    assert_eq!(mul_all_primitive_integers(SmallNums::_7), SmallNums::_7);
    assert_eq!(mul_all_primitive_integers(Exact::new(7)), Exact::new(7));
    assert_eq!(
        mul_all_primitive_integers(Unique::default()),
        Unique::default()
    );

    assert_eq!(negate_modulus(SmallNums::_3), SmallNums::_7);
    assert_eq!(negate_modulus(Exact::new(3)), Exact::new(253));
    assert_eq!(negate_modulus(Unique::default()), Unique::default());
}

#[test]
fn test_modulus_type_adds_every_primitive_integer() {
    assert_eq!(add_all_primitive_integers(SmallNums::_0), SmallNums::_2);
    assert_eq!(add_all_primitive_integers(Exact::new(0)), Exact::new(12));
    assert_eq!(
        add_all_primitive_integers(Unique::default()),
        Unique::default()
    );
}

#[test]
fn test_divisor_conversion() {
    const SMALL_U16: u16 = SmallNums::divisor::<u16>();
    const SMALL_F32: f32 = SmallNums::divisor::<f32>();
    assert_eq!(SMALL_U16, 10);
    assert_float_absolute_eq!(SMALL_F32, 10.0);
    assert_eq!(SmallNums::divisor::<u8>(), 10);
    assert_eq!(SmallNums::divisor::<i8>(), 10);
    assert_eq!(SmallNums::divisor::<usize>(), 10);
    assert_eq!(SmallNums::divisor::<isize>(), 10);
    assert_eq!(<SmallNums as cyclique::DivisorAs<u16>>::__divisor(), 10u16);

    assert_eq!(LargeNums::divisor::<u8>(), 240);
    assert_float_absolute_eq!(SmallNums::divisor::<f64>(), 10.0);
    assert_float_absolute_eq!(LargeNums::divisor::<f32>(), 240.0);
    assert_eq!(Exact::divisor::<u16>(), 256u16);
    assert_eq!(Exact::divisor::<i16>(), 256i16);
    assert_float_absolute_eq!(Exact::divisor::<f64>(), 256.0);
    assert_eq!(Unique::divisor::<u8>(), 1);
    assert_eq!(Unique::divisor::<i8>(), 1);
    assert_float_absolute_eq!(Unique::divisor::<f32>(), 1.0);
    assert_eq!(BigOdd::divisor::<u128>(), 18_446_744_073_709_551_617u128);
}

#[test]
fn test_modulus_type_trait() {
    assert_eq!(<SmallNums as ModulusType>::DIVISOR, 10u8);
    assert_eq!(<Exact as ModulusType>::DIVISOR, 0u8);
    assert_eq!(<BigOdd as ModulusType>::DIVISOR, 18446744073709551617u128);
    assert_eq!(<Boundary128 as ModulusType>::DIVISOR, 0u128);
    assert_eq!(<Unique as ModulusType>::DIVISOR, ());
    assert_eq!(size_of::<cyclique::NonZero<Unique>>(), 0);
    assert_eq!(size_of::<Option<cyclique::NonZero<Unique>>>(), 0);
}

#[test]
fn test_non_boundary_types() {
    check_type!(SmallNums, 10);
    check_type!(LargeNums, 240);
    check_type!(Greater, 400);
    check_type!(Huge, 65537);
    check_type!(Pow2, 128);
    check_type!(Pow2Wide, 1099511627776);
    check_type!(DayOfWeek, 7);
    check_type!(Month, 12);
}

#[test]
fn test_boundary_types() {
    check_type!(Exact, 256);
    check_type!(Boundary16, 65536);
    check_type!(Boundary32, 4294967296);
    check_type!(Boundary64, 18446744073709551616);
    check_type!(Boundary128, 0);
}

#[test]
fn test_wide_moduli() {
    check_type!(BigOdd, 18446744073709551617);
    check_type!(BigEven, 36893488147419103234);
    check_type!(BigEvenLargeShift, 255211775190703847597530955573826158592);
    check_type!(BigPow2, 1267650600228229401496703205376);
    check_type!(MaxOdd, 340282366920938463463374607431768211455);
}

#[test]
fn test_random_ops() {
    check_random!(SmallNums, 10, 200);
    check_random!(LargeNums, 240, 200);
    check_random!(Greater, 400, 200);
    check_random!(Huge, 65537, 200);
    check_random!(Pow2, 128, 200);
    check_random!(Pow2Wide, 1099511627776, 200);
    check_random!(Exact, 256, 200);
    check_random!(Boundary16, 65536, 200);
    check_random!(Boundary32, 4294967296, 200);
    check_random!(Boundary64, 18446744073709551616, 200);
    check_random!(Boundary128, 0, 200);
    check_random!(BigOdd, 18446744073709551617, 500);
    check_random!(BigEven, 36893488147419103234, 500);
    check_random!(
        BigEvenLargeShift,
        255211775190703847597530955573826158592,
        500
    );
    check_random!(BigPow2, 1267650600228229401496703205376, 200);
    check_random!(MaxOdd, 340282366920938463463374607431768211455, 500);
}

#[test]
fn test_wide_mul_identities() {
    // 2^64 + 1, so 2^64 is a square root of unity.
    let two_64 = BigOdd::from(18446744073709551616u128);
    assert_eq!(*(two_64 * two_64), 1);
    assert_eq!(*(two_64 * two_64 * two_64), 18446744073709551616);

    // Modulo 2^128 - 1, the value 2^128 - 2 is -1, whose square is 1.
    let minus_one = MaxOdd::from(u128::MAX - 1);
    assert_eq!(*(minus_one * minus_one), 1);

    let big_pow2 = BigPow2::from(1267650600228229401496703205375u128);
    assert_eq!(*(big_pow2 * big_pow2), 1);
}

const CONST_SUM: SmallNums = SmallNums::_1 + SmallNums::_2;
const CONST_PRODUCT: SmallNums = SmallNums::_7 * 3u8;
const CONST_DIFFERENCE: SmallNums = SmallNums::_2 - 5i8;
const CONST_SIGNED_PRODUCT: SmallNums = SmallNums::_3 * -3i8;
const CONST_WIDE_ADD: SmallNums = SmallNums::_3 + 1000u128;
const CONST_BOUNDARY_PRODUCT: Exact = Exact::new(200) * 2u64;
const CONST_BIG_SQUARE: BigOdd =
    BigOdd::from(18_446_744_073_709_551_616u128) * BigOdd::from(18_446_744_073_709_551_616u128);
const CONST_BIG_EVEN_PRODUCT: BigEven = BigEven::from(3u128) * BigEven::from(5u128);
const CONST_BIG_POW2_PRODUCT: BigPow2 = BigPow2::from(2u128) * BigPow2::from(3u128);

#[test]
fn test_const_ops() {
    assert_eq!(CONST_SUM, SmallNums::_3);
    assert_eq!(CONST_PRODUCT, SmallNums::_1);
    assert_eq!(CONST_DIFFERENCE, SmallNums::_7);
    assert_eq!(CONST_SIGNED_PRODUCT, SmallNums::_1);
    assert_eq!(CONST_WIDE_ADD, SmallNums::_3);
    assert_eq!(CONST_BOUNDARY_PRODUCT, Exact::new(144));
    assert_eq!(*CONST_BIG_SQUARE, 1);
    assert_eq!(*CONST_BIG_EVEN_PRODUCT, 15);
    assert_eq!(*CONST_BIG_POW2_PRODUCT, 6);
}

#[test]
fn test_from_reduces() {
    assert_eq!(*SmallNums::from(123_456_789u128), 9);
    assert_eq!(*SmallNums::from(-123_456_789i128), 1);
    assert_eq!(*SmallNums::from(-1i8), 9);
    assert_eq!(*Exact::from(511u16), 255);
    assert_eq!(*Exact::from(-1i8), 255);
    assert_eq!(*Boundary128::from(-1i8), u128::MAX);
    assert_eq!(*Pow2::from(255u8), 127);
    assert_eq!(*BigOdd::from(20_000_000_000_000_000_000u128), {
        20_000_000_000_000_000_000u128 % 18_446_744_073_709_551_617u128
    });
}

#[cfg(feature = "serde")]
mod serde_support {
    use super::*;

    #[test]
    fn serde_round_trip_for_pattern_type() {
        assert_eq!(serde_json::to_string(&SmallNums::_9).unwrap(), "9");
        assert_eq!(
            serde_json::from_str::<SmallNums>("9").unwrap(),
            SmallNums::_9
        );
        assert!(serde_json::from_str::<SmallNums>("10").is_err());
    }

    #[test]
    fn serde_round_trip_for_boundary_type() {
        let value = Exact::new(255);
        assert_eq!(serde_json::to_string(&value).unwrap(), "255");
        assert_eq!(serde_json::from_str::<Exact>("255").unwrap(), value);
    }

    #[test]
    fn serde_round_trip_for_enum() {
        assert_eq!(serde_json::to_string(&DayOfWeek::Friday).unwrap(), "5");
        assert_eq!(
            serde_json::from_str::<DayOfWeek>("5").unwrap(),
            DayOfWeek::Friday
        );
        assert!(serde_json::from_str::<DayOfWeek>("7").is_err());
    }

    #[test]
    fn serde_round_trip_for_zero_sized_type() {
        assert_eq!(serde_json::to_string(&Trivial).unwrap(), "0");
        assert_eq!(serde_json::from_str::<Trivial>("0").unwrap(), Trivial);
        assert_eq!(serde_json::from_str::<Trivial>("1").unwrap(), Trivial);
    }

    #[test]
    fn serde_round_trip_for_wide_types() {
        let value = Greater::from(399u16);
        assert_eq!(serde_json::to_string(&value).unwrap(), "399");
        assert_eq!(serde_json::from_str::<Greater>("399").unwrap(), value);
        assert!(serde_json::from_str::<Greater>("400").is_err());

        let value = BigOdd::from(123u128);
        assert_eq!(serde_json::to_string(&value).unwrap(), "123");
        assert_eq!(serde_json::from_str::<BigOdd>("123").unwrap(), value);

        let value = Boundary64::new(u64::MAX);
        assert_eq!(
            serde_json::from_str::<Boundary64>(&value.to_string()).unwrap(),
            value
        );
    }
}

#[cfg(feature = "rkyv")]
mod rkyv_support {
    use super::*;
    use rkyv::{from_bytes, rancor::Error, to_bytes};

    #[test]
    fn rkyv_round_trip_for_pattern_type() {
        let bytes = to_bytes::<Error>(&SmallNums::_9).unwrap();
        let value: SmallNums = from_bytes::<SmallNums, Error>(&bytes).unwrap();
        assert_eq!(value, SmallNums::_9);
    }

    #[test]
    fn rkyv_rejects_out_of_range_residue() {
        let bytes = to_bytes::<Error>(&10u8).unwrap();
        assert!(from_bytes::<SmallNums, Error>(&bytes).is_err());

        let bytes = to_bytes::<Error>(&7u8).unwrap();
        assert!(from_bytes::<DayOfWeek, Error>(&bytes).is_err());
    }

    #[test]
    fn rkyv_round_trip_for_boundary_type() {
        let value = Exact::new(255);
        let bytes = to_bytes::<Error>(&value).unwrap();
        let value: Exact = from_bytes::<Exact, Error>(&bytes).unwrap();
        assert_eq!(value, Exact::new(255));
    }

    #[test]
    fn rkyv_round_trip_for_enum() {
        let bytes = to_bytes::<Error>(&DayOfWeek::Friday).unwrap();
        let value: DayOfWeek = from_bytes::<DayOfWeek, Error>(&bytes).unwrap();
        assert_eq!(value, DayOfWeek::Friday);
    }

    #[test]
    fn rkyv_round_trip_for_zero_sized_type() {
        let value = Trivial;
        let bytes = to_bytes::<Error>(&value).unwrap();
        let value: Trivial = from_bytes::<Trivial, Error>(&bytes).unwrap();
        assert_eq!(value, Trivial);
    }

    #[test]
    fn rkyv_round_trip_for_wide_types() {
        let value = Greater::from(399u16);
        let bytes = to_bytes::<Error>(&value).unwrap();
        let value: Greater = from_bytes::<Greater, Error>(&bytes).unwrap();
        assert_eq!(value, Greater::from(399u16));

        let value = BigOdd::from(123u128);
        let bytes = to_bytes::<Error>(&value).unwrap();
        let value: BigOdd = from_bytes::<BigOdd, Error>(&bytes).unwrap();
        assert_eq!(value, BigOdd::from(123u128));

        let value = Boundary64::new(u64::MAX);
        let bytes = to_bytes::<Error>(&value).unwrap();
        let value: Boundary64 = from_bytes::<Boundary64, Error>(&bytes).unwrap();
        assert_eq!(value, Boundary64::new(u64::MAX));
    }

    #[test]
    fn rkyv_rejects_out_of_range_wide_residue() {
        let bytes = to_bytes::<Error>(&400u16).unwrap();
        assert!(from_bytes::<Greater, Error>(&bytes).is_err());
    }
}

#[test]
fn test_overflowing_self_arithmetic() {
    assert_eq!(
        SmallNums::from(6u8).overflowing_add(SmallNums::from(7u8)),
        (SmallNums::from(3u8), true)
    );
    assert_eq!(
        SmallNums::from(3u8).overflowing_add(SmallNums::from(4u8)),
        (SmallNums::from(7u8), false)
    );
    assert_eq!(
        SmallNums::from(3u8).overflowing_sub(SmallNums::from(4u8)),
        (SmallNums::from(9u8), true)
    );
    assert_eq!(
        SmallNums::from(4u8).overflowing_sub(SmallNums::from(3u8)),
        (SmallNums::from(1u8), false)
    );

    // Modulus above half of the representation type.
    assert_eq!(
        LargeNums::from(200u8).overflowing_add(LargeNums::from(100u8)),
        (LargeNums::from(60u8), true)
    );
    assert_eq!(
        LargeNums::from(20u8).overflowing_sub(LargeNums::from(30u8)),
        (LargeNums::from(230u8), true)
    );
    assert_eq!(
        LargeNums::from(100u8).overflowing_add(LargeNums::from(100u8)),
        (LargeNums::from(200u8), false)
    );
    assert_eq!(
        LargeNums::from(200u8).overflowing_sub(LargeNums::from(100u8)),
        (LargeNums::from(100u8), false)
    );

    // Boundary modulus.
    assert_eq!(
        Exact::new(200).overflowing_add(Exact::new(100)),
        (Exact::new(44), true)
    );
    assert_eq!(
        Exact::new(100).overflowing_add(Exact::new(100)),
        (Exact::new(200), false)
    );
    assert_eq!(
        Exact::new(0).overflowing_sub(Exact::new(1)),
        (Exact::new(255), true)
    );
    assert_eq!(
        Boundary128::from(u128::MAX).overflowing_add(Boundary128::from(u128::MAX)),
        (Boundary128::from(u128::MAX - 1), true)
    );
    assert_eq!(
        Boundary128::from(0u8).overflowing_sub(Boundary128::from(u128::MAX)),
        (Boundary128::from(1u8), true)
    );

    // Power-of-two non-boundary modulus.
    assert_eq!(
        Pow2::from(100u8).overflowing_add(Pow2::from(100u8)),
        (Pow2::from(72u8), true)
    );
    assert_eq!(
        Pow2::from(0u8).overflowing_sub(Pow2::from(100u8)),
        (Pow2::from(28u8), true)
    );

    // Zero-sized modulus.
    assert_eq!(
        Unique::default().overflowing_add(Unique::default()),
        (Unique::default(), false)
    );
    assert_eq!(
        Unique::default().overflowing_sub(Unique::default()),
        (Unique::default(), false)
    );
}

#[test]
fn test_sum_and_product() {
    assert_eq!(
        [SmallNums::_1, SmallNums::_2, SmallNums::_3]
            .into_iter()
            .sum::<SmallNums>(),
        SmallNums::_6
    );
    assert_eq!(
        [SmallNums::_1, SmallNums::_2, SmallNums::_3]
            .into_iter()
            .product::<SmallNums>(),
        SmallNums::_6
    );
    assert_eq!(std::iter::empty::<SmallNums>().sum::<SmallNums>(), SmallNums::_0);
    assert_eq!(std::iter::empty::<DayOfWeek>().sum::<DayOfWeek>(), DayOfWeek::Sunday);
    assert_eq!(
        std::iter::empty::<DayOfWeek>().product::<DayOfWeek>(),
        DayOfWeek::Monday
    );
    assert_eq!(
        std::iter::empty::<SmallNums>().product::<SmallNums>(),
        SmallNums::_1
    );

    assert_eq!(
        [LargeNums::_10, LargeNums::_20].into_iter().sum::<LargeNums>(),
        LargeNums::_30
    );
    assert_eq!(
        [LargeNums::_10, LargeNums::_20]
            .into_iter()
            .product::<LargeNums>(),
        LargeNums::_200
    );

    assert_eq!(std::iter::empty::<Unique>().sum::<Unique>(), Unique::default());
    assert_eq!(
        std::iter::empty::<Unique>().product::<Unique>(),
        Unique::default()
    );
}

#[test]
fn test_nonzero_product() {
    use cyclique::NonZero;

    let two = NonZero::new(DayOfWeek::Tuesday).unwrap();
    let three = NonZero::new(DayOfWeek::Wednesday).unwrap();
    let product = [two, three].into_iter().product::<NonZero<DayOfWeek>>();
    assert_eq!(product.get(), DayOfWeek::Saturday);

    let one = NonZero::new(DayOfWeek::Monday).unwrap();
    let empty = std::iter::empty::<NonZero<DayOfWeek>>()
        .product::<NonZero<DayOfWeek>>();
    assert_eq!(empty.get(), one.get());

    let one = NonZero::new(Binary::_1).unwrap();
    let a = NonZero::new(Binary::_1).unwrap();
    assert_eq!(
        [a, a].into_iter().product::<NonZero<Binary>>().get(),
        one.get()
    );
}
