# cyclique

Generate number types whose values are integers modulo a compile-time divisor.

Two values are equivalent when ![a ≡ b (mod n)](assets/formulas/congruence.svg).

This repository contains the `cyclique` crate at the workspace root and the
`cyclique_macro` procedural-macro crate in `cyclique_macro/`.

`cyclique` enables its `std` and `num` features by default. `std` uses the
standard library's const floating-point rounding methods; disabling default
features builds for `no_std` using an internal const rounding implementation.
`num` implements `num_traits::{Zero, One, ConstZero, ConstOne}` for generated
types that support the required arithmetic. The crate does not require `alloc`. The
optional `serde` and `rkyv` integrations are configured without their default
std/alloc features; downstream crates can enable additional features on those
dependencies when needed.

## Example

```rust,ignore
use cyclique::rounding::{Floor, Round};
use cyclique::{ModulusFromFloat, ModulusType, new_modulus_type};

new_modulus_type! {
    pub struct Mod7(7);
}

assert_eq!(Mod7::_3 + Mod7::_4, Mod7::_0);
assert_eq!(Mod7::_3 * Mod7::_5, Mod7::_1);
assert_eq!(Mod7::_3.recip(), Some(Mod7::_5));
assert_eq!(Mod7::divisor::<u16>(), 7);
assert_eq!(Mod7::divisor::<f64>(), 7.0);
assert_eq!(Mod7::from_float::<Round>(3.5f32), Mod7::_4);
assert_eq!(Mod7::from_ratio::<Floor>(0.5f64), Mod7::_3);
assert_eq!(
    Mod7::_6.add_with_quotient::<u8, Mod7>(Mod7::_5),
    (1, Mod7::_4),
);
```

## Quotients

`add_with_quotient`, `sub_with_quotient`, and `mul_with_quotient` return both the quotient
discarded by modular reduction and the resulting residue, in that order. The right-hand side may be another value of the
modulus type or one of the twelve primitive integer types. For `a op b`, the quotient is the
floor quotient of the exact integer operation relative to the modulus, including negative
results; a primitive operand is not reduced before the quotient is computed.

The quotient type is chosen at the call site and must be able to represent the operation's
quotient range; an unsuitable type is rejected at compile time.

```rust,ignore
let (quotient, residue) = a.add_with_quotient::<u8, Mod7>(b); // b: Mod7
let (quotient, residue) = a.add_with_quotient::<i16, i8>(-7); // primitive rhs
```

## Rounding

`ModulusFromFloat::{from_float, from_ratio}` accept a rounding mode from
[`rounding`](rounding): `Floor`, `Ceil`, `Round`, `Trunc`, or `RoundTiesEven`.

```rust,ignore
use cyclique::rounding::{Floor, RoundTiesEven};

assert_eq!(Mod7::from_float::<RoundTiesEven>(3.5), Mod7::_4);
assert_eq!(Mod7::from_ratio::<Floor>(0.5), Mod7::_3);
```

## Non-zero values

`NonZero<T>` is available for every generated `ModulusType`, regardless of the `inverse`
configuration. Disabling `inverse` only removes the reciprocal method; it does not affect
`NonZero` construction.

## Signed values

`Signed<T>` stores an explicit sign. `Signed::Negative(value)` keeps the
original residue and represents its additive inverse.

```rust,ignore
use cyclique::Signed;

assert!(matches!(
    Signed::new(Mod7::_7, false),
    Signed::Negative(_)
));
```

## Configuration

Self-addition, self-multiplication, inversion, `Debug`, and `Display` can be enabled or disabled
per type:

```rust,ignore
#[cyclique(add_self = true, mul_self = false, inverse = false, debug = true, display = false)]
```

All options default to `true`. Generated `Debug` implementations print structs as
`TypeName(value)` and enums as `TypeName::Variant`. Generated `Display` implementations print
structs as the plain residue and enums as the variant name.

## Comparison with `num-modular`

[`num-modular`](https://crates.io/crates/num-modular) is a general-purpose
runtime modular-arithmetic library. `cyclique` instead generates a distinct
type for each compile-time modulus.

| | `cyclique` | `num-modular` |
|---|---|---|
| Modulus | Fixed in the type and generated code | Passed at runtime |
| Representation | A generated newtype constrained to a valid residue range | Generic integers or runtime `ModularInteger` wrappers |
| `const` | Generated `const fn` and `const impl` where possible | Primarily runtime operations |
| Type safety | Residue range and `NonZero` niche are encoded in the type | No equivalent type-level residue guarantee |
| Specialized paths | Boundary, power-of-two, small-modulus, and Montgomery paths selected at expansion time | Montgomery, Mersenne, Solinas, and other runtime reducers |
| Additional API | Quotients, rounding, signed values, `num_traits` integration | Modular inverse and power APIs, optional `num-bigint` support |
| `no_std` | Supported without `alloc` | Supported; `std` is an optional feature |
| Best fit | A small, fixed set of moduli with compile-time guarantees | Moduli known only at runtime, generic modular algorithms, or big integers |

The two crates overlap in modular addition, subtraction, multiplication,
inversion, and exponentiation. `cyclique`'s purpose is the type-level layer:
fixed moduli, constrained residues, niche optimization, and `const`-friendly
generated operations. `num-modular` is the better fit when the modulus is a
runtime value, when arbitrary-precision integers are required, or when a
general-purpose reducer is needed. `cyclique` therefore does not aim to replace
`num-modular`; it occupies a different API and abstraction level.

See the [`num-modular` documentation](https://docs.rs/num-modular/) for its
runtime reducer and modular-integer API.

## Features

- `std` (default): use standard-library const rounding methods.
- `num` (default): implement `num_traits::{Zero, One, ConstZero, ConstOne}`.
- `serde` and `rkyv`: optional serialization support.
- Moduli larger than `u64::MAX` intentionally never generate prime-only
  methods, even when the modulus is prime. The macro cannot certify such a
  modulus without a primality proof; treating a probable prime as proven could
  make the prime `NonZero` product or division unsound for a composite modulus.
  This conservative rule can omit methods for large primes, but it never
  misclassifies a composite modulus as prime.
