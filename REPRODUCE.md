# Reproduce the Lean checks

Install [Elan](https://github.com/leanprover/elan) and Git. The first build needs network access to obtain the pinned toolchain and Mathlib dependencies.

From the repository root, run the following commands.

```sh
cd lean
lake exe cache get
lake --wfail build
```

The cache command is optional. It downloads prebuilt Mathlib files to shorten the build. The toolchain is Lean 4.24.0 and Lake reads the exact dependency revisions from [the manifest](lean/lake-manifest.json).

The build accepts the theorem files and the base-ten check, which gives nine right-truncatable and eleven left-truncatable two-digit primes. The [axiom audit](lean/README.md) covers all 15 public theorems. Each depends only on `propext`, `Classical.choice`, and `Quot.sound`.
