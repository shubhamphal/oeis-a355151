# oeis-a355151

Lean 4 formalization resolving Paul D. Hanna's 2022 congruence conjectures `(C.1)`-`(C.3)` on [OEIS sequence A355151](https://oeis.org/A355151) and companion [OEIS sequence A354651](https://oeis.org/A354651) within the one-parameter Mobius-Jacobi reversion family `A^(u)(x) = C(x / (1 + u x))`, where `C(x)` is the compositional inverse of `h(x) = sum_{n >= 1} (-1)^(n-1) x^(n^2)` (sign-conjugate to Vladimir Reshetnikov's [OEIS sequence A259938](https://oeis.org/A259938)).

## Main results

- **Modulo-8 localization and sharp 2-adic valuation spectrum** (`oddSquareRev_and_lagrange`, `evenLiftSeries_localization_mod_eight`, `halfThetaRev_shift_congruences`, `halfThetaRev_two_adic_spectrum_sharp`): writes `C(z) = S(w(z))` with `w(z) = z + sum_{k >= 1} C(z)^(4 k^2)`, proves single-monomial localization of `w(z)` modulo `8`, derives the `2`-adic shift congruences on `c_r`, and establishes the sharp `8`-periodic lower bound `(1, 0, 1, 2, 0, 1, 3, 2)` on `v_2(c_r)` (including `c_38 == 8 (mod 16)`).
- **Universal 2-adic hierarchy and Hanna's conjectures** (`mobiusTheta_mod_two_and_infinitude`, `mobiusTheta_mod_four_hierarchy`, `mobiusTheta_mod_eight_supercongruences`, `a355151_hanna_conjectures`, `a354651_hanna_conjectures`): proves `a_(4n)^(u) == 0 (mod 2)`, six-way octic parity constancy across `8m + {1, 2, 3, 5, 6, 7}` for all odd `u`, unconditional infinitude of both parity classes via modulo-`2` Cartier operators, `a_(4n+1)^(u) == a_(4n+3)^(u) (mod 4)` and modulo-`4` prefix-sum laws, and modulo-`8` octad and hexadecad supercongruences (including `a_(8m+1)^(u) + a_(8m+3)^(u) + a_(8m+5)^(u) + a_(8m+7)^(u) == 0 (mod 8)`), resolving `(C.1)`-`(C.3)` for both `A355151` and `A354651`.
- **Complementary 3-adic laws and formal Jacobi/Lambert identities** (`thetaFour_eq_and_subst`, `halfThetaRev_spec`, `mobiusTheta_functional_equation`, `a355151_and_a354651_spec`, `halfThetaRev_and_mobiusTheta_mod_three`, `jacobi_product_and_lambert_identities`): proves `c_(3m+2) == 0 (mod 3)`, `c_(3m) == -c_(3m-8) (mod 3)` (`m >= 3`), and two- and five-term modulo-`3` recurrences for `A^(u)` whenever `3` does not divide `u`, alongside first-principles formal proofs of the Jacobi triple product, Euler cube identity, and two- and four-square Lambert-series identities in `PowerSeries Int`.

## Repository layout

- `OeisA355151.lean` -- self-contained definitions and complete proofs of all 15 exported theorems, importing only `Mathlib.Data.Int.ModEq` and `Mathlib.RingTheory.PowerSeries.Substitution`.
- `Challenge.lean` and `Solution.lean` -- statement and solution entrypoints checked by `comparator.json`.
- `paper/oeis_a355151.tex` and `paper/oeis_a355151.pdf` -- companion exposition with numerical tables and line-anchored declaration summary.
- `formalization.yaml` -- [Palomar](https://submit.palomar-registry.org/) `v0.4` metadata record.

## Verification

Toolchain: `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2` (see `lean-toolchain` and `lakefile.toml`).

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

## License

Apache License 2.0 (see `LICENSE`).
