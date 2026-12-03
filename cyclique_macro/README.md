# cyclique_macro

`cyclique_macro` contains `new_modulus_type!`, the proc macro behind `cyclique`. Use it through the `cyclique` crate rather than depending on this crate directly.

## Example

```rust,ignore
use cyclique::new_modulus_type;

new_modulus_type! {
    pub struct Mod7(7);
}

assert_eq!(Mod7::_3 + Mod7::_4, Mod7::_0);
```

## License

MIT
