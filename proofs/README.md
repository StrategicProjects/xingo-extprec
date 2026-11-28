# Machine-checked proofs for `xingo-extprec`

This directory holds proofs, checked by the Rocq prover, of some error bounds
stated in the chapters of `xingo-extprec` (issue xingo-extprec#2). It is not
part of the published crate (`exclude` in `Cargo.toml`), and none of the
tools below is a dependency of the crate: they are needed only to recheck the
proofs.

## Recheck everything

```sh
crates/extprec/proofs/check.sh            # everything, about 5 min
crates/extprec/proofs/check.sh --quick    # proofs only, about 2.5 min
```

The script (times on an Apple M-series laptop) regenerates the Gappa
certificates, regenerates `rocq/Tables.v` from `src/elementary/tables.rs`
with `tools/gen_tables.py` and requires it to be identical to the committed
file, checks every Rocq file, checks that the theorems rest on no
assumption besides the standard axioms of Rocq's real numbers, runs every
**mutant** (a wrong constant or a wrong step) and requires each one to be
rejected, and finally evaluates concrete counterexamples to the mutated
statements in exact rational arithmetic. It exits with a non-zero status if a
proof fails, a mutant is accepted or a counterexample does not refute its
mutant. With `--quick` it stops after the proofs and the check of the
assumptions (no mutants, no counterexamples). After a change of a table,
regenerate the statements with

```sh
cd crates/extprec/proofs
python3 -I tools/gen_tables.py ../src/elementary/tables.rs rocq/L6.v > rocq/Tables.v
```

Scratch files go to `proofs/_build/` (git-ignored).

In the mirror, the workflow `.github/workflows/proofs.yml` runs the same
script in a job of its own (Ubuntu 24.04, pinned tool versions, the opam
root cached), in full: on pushes and pull requests that touch `proofs/`,
`src/dd.rs`, `src/eft.rs`, `src/kernels.rs`, `src/elementary.rs` or
`src/elementary/tables.rs`, weekly, and on demand.

Tools: Gappa 1.8.3, Rocq 9.2.0, Flocq 4.2.2, the Gappa support library for
Rocq (`coq-gappa`) 1.11.0, Coq Interval (`coq-interval`) 4.11.5 with its
dependencies Coquelicot 3.4.5, MathComp 2.6.0 and Bignums 9.0.0+rocq9.2, and
Python >= 3.13 (`math.fma`) for the
counterexamples (that step is skipped without it). `check.sh` uses `gappa` and
`rocq` from `PATH`, or else the opam switch named by `XINGO_PROOFS_SWITCH`
(default `xingo-proofs`):

```sh
opam switch create xingo-proofs ocaml-base-compiler.5.2.1
opam repo add rocq-released https://rocq-prover.org/opam/released
opam install --switch=xingo-proofs rocq-core.9.2.0 rocq-stdlib.9.2.0 \
  coq-flocq.4.2.2 coq-gappa.1.11.0
# Coq Interval: keep rocq-core.9.2.0 in the same command, or opam moves Rocq
# to a newer version (MathComp 2.6 allows it) and coq-gappa 1.11.0 breaks.
opam install --switch=xingo-proofs rocq-core.9.2.0 coq-interval.4.11.5 \
  coq-coquelicot.3.4.5 coq-mathcomp-ssreflect.2.6.0 coq-bignums.9.0.0+rocq9.2
# Gappa 1.8.3 is newer than the opam package (1.6.0): build it from
# https://gappa.gitlabpages.inria.fr/releases/gappa-1.8.3.tar.gz
# (./configure --prefix=$(opam var --switch=xingo-proofs prefix); ./remake; ./remake install)
```

On macOS with a Command Line Tools SDK newer than the running system (SDK
27 on macOS 26), OCaml must be configured with `ac_cv_func_pipe2=no
ac_cv_func_dup3=no`: the SDK declares `pipe2` and `dup3` for macOS 27, they
are weakly linked, and every `Unix.pipe` then crashes (dune included).

## What is proved

The model of binary64 is Flocq's `FLT_exp (-1074) 53` format (subnormals
included) with round-to-nearest-even (`rocq/Model.v`). Flocq's format has no
largest exponent, so each theorem also bounds every rounded intermediate
result by `2^965` or less, which excludes overflow; below `2^1024` an IEEE 754
operation returns exactly the rounded value of the model.

| Bound (chapter) | File | Statement proved | Hypotheses |
|---|---|---|---|
| `dd²`, Algorithm M3 (11.2), `3u²` | `rocq/M3.v`, `gappa/m3_*.g` | `\|z_h + z_l − x²\| ≤ 3·2⁻¹⁰⁶ x²`; the 2Prod error term, `2 x_h` and the final Fast2Sum are exact; `z_h = RN(z_h + z_l)`; all intermediates `≤ 2⁹⁶⁵` | `x_h`, `x_l` binary64, `x_h = RN(x_h + x_l)`, `2⁻⁴⁸⁰ ≤ \|x_h\| ≤ 2⁴⁸⁰` |
| `dd · f64`, Algorithm M1 (11.2), `2u²` | `rocq/M1.v` | `\|z_h + z_l − x y\| ≤ 2·2⁻¹⁰⁶\|x y\|`; exactness and magnitudes as for M3 | as for M3, and `y` binary64 with `2⁻⁴⁸⁰ ≤ \|y\| ≤ 2⁴⁸⁰` |
| `dd / f64`, Algorithm D1 (11.2), `3u²` | `rocq/D1.v` | `\|z_h + z_l − x/y\| ≤ 3·2⁻¹⁰⁶ \|x/y\|`; `π_ℓ`, `δ_h`, `δ'` and the final Fast2Sum are exact; `z_h = RN(z_h + z_l)`; all intermediates `≤ 2⁹⁶⁵` | as for M1 |
| `√dd`, Algorithm R (11.2), `25/8 u²` | `rocq/R.v`, `gappa/r_*.g` | `\|z_h + z_l − √x\| ≤ (25/8)·2⁻¹⁰⁶ √x`; `ρ₁`, `2 s_h` and the final Fast2Sum are exact; `z_h = RN(z_h + z_l)`; all intermediates `≤ 2⁹⁶⁵` | `x_h`, `x_l` binary64, `x_h = RN(x_h + x_l)`, `2⁻⁴⁸⁰ ≤ x_h ≤ 2⁴⁸⁰` |
| Lemma S (11.11, (C5)): a tiny addend to a dd | `rocq/S.v` | A1 with `\|b\| ≤ 2⁻¹⁰u\|a_h\|` returns `s_h = a_h`, `s_ℓ = b` and `\|z_h + z_l − (a + b)\| ≤ u²\|a_h\|(1 + 2⁻⁹)` | `a_h`, `a_ℓ`, `b` binary64, `a_h = RN(a_h + a_ℓ)`; no lower bound on `a_h`; overflow excluded (every value is at most `2\|a_h\|`) |
| Lemma L6 (11.11): `e ln 2` | `rocq/L6.v` | `\|s + v − e ln 2\| ≤ (1 + 2⁻⁴⁰)u²\|e ln 2\|` (`lemma_L6_ln2`); `a`, `q`, the Fast2Sum and the final 2Sum exact; `\|A + B + C − ln 2\| ≤ 2⁻¹⁵⁷` by Coq Interval (`ln2_split`); the arithmetic holds for any `L` within `2⁻¹⁵⁷` of `A + B + C` (`lemma_L6`) | `e` integer, `1 ≤ \|e\| ≤ 2047`; binary64 |
| Truncated series (11.11, (C7)) | `rocq/Taylor.v` | the mathematical remainder, for every real argument in the interval: `\|eʳ − 1 − P(r)\| ≤ 2⁻¹¹¹\|P(r)\|` (E3, `P = r + r²Σ_{m=2}^{11} r^(m−2)/m!`; also `≤ 1.01 ρ_E^11/12!·\|r\|`); `2⁻¹¹⁴\|P\|` for M1 (13 terms); `\|ln(1 + z) − L(z)\| ≤ 2⁻¹¹⁴\|L(z)\|` (L4, 20 terms); `\|sin r − S(r)\| ≤ 2⁻¹²²\|sin r\|` and `≤ \|r\|³¹/31!` (S2, 14 terms); `10⁻³u²\|sin h\|` (`sin(r/2)`, 11 terms); `\|atan t − A(t)\| ≤ 2⁻¹²⁰\|atan t\|` (T1, 9 terms) | `\|r\| ≤ 0.005 43` (E3), `1/64` (M1); `\|z\| ≤ 0.0218`; `\|r\| ≤ 0.7854`, `\|h\| ≤ 0.3927`; `\|t\| ≤ 1/64` (the intervals of the chapter, not proved here); exact rational coefficients |
| Tables (11.11) | `rocq/Tables.v` (generated by `tools/gen_tables.py` from `src/elementary/tables.rs`) | each of the 500 nonzero double-double entries: `\|(hi + lo)/c − 1\| ≤ u²(1 + u)`; the three entries of value 0 are `(0, 0)`; `LN2_64`: `\|C₁ + C₂ + C₃ − ln 2/64\| ≤ 2⁻¹⁶⁶`; `TWO_OVER_PI`, `PI_OVER_4`: `W ≤ 2ᵏv < W + 1` (`k = 1408`, `v = 2/π`; `k = 320`, `v = π/4`); `LN2_SPLIT` is `A`, `B`, `C` of `L6.v` | `hi`, `lo` the exact rationals of the bit patterns, decoded by the generator; the value `c` of each table from its doc comment |
| `dot2_err`, step C5 (11.5) | `rocq/C5.v` | `(n + 3)u / (1 − (2n + 5)u) · e + nη/2 ≤ β` for the `β` computed by `result_with_bound`; `a`, `1 − 2a`, `δ` exact or bounded by `2⁵²` | `n` integer, `1 ≤ n`, `n + 3 < 2⁵²`; `e` real, `e ≥ 0` |

Notes.

* **M1** was first proved with Gappa only as `2u²(1 + 2⁻³⁷)`; the exact
  `2u²` is proved in Rocq (`m1_core`, below), underflow included. Muller &
  Rideau had proved `2u²` in Coq with an unlimited exponent range.
* **Truncated series** (`Taylor.v`). The statements are about the series
  only: the evaluation of the polynomial in double-double (Lemma H, the rest
  of each theorem of Chapter 11.11), the argument reduction and the bound on
  the size of its result, the table entries `INV_FACT` and `INV_INT` (here
  exact rationals) and the cut-offs at `2⁻⁴⁰⁰` are not covered. The proofs:
  Taylor–Lagrange (Coquelicot) for `exp`; the mean value theorem on the
  remainder, whose derivative is a geometric remainder, for `ln` and `atan`;
  the alternating bounds `sin_bound` of the standard library for `sin`; the
  last inequality, in `a = |x|` over `[0, ρ]`, by Coq Interval with
  big-integer floats. The intermediate step of Theorem L is
  `ζ²⁰/(21(1 − ζ))·|z|` (`ln_series_tail`); the chapter first wrote
  `ζ²⁰/21·|z|`, false for `z < 0` (the tail does not alternate there; at
  `z = −ζ` it is `1.0213` times that value), and was corrected after this
  proof. The final `2⁻¹¹⁴|L|` (`ln_series`) and the bound of Theorem L were
  not affected.
* **Tables** (`Tables.v`). `check.sh` regenerates the file from
  `tables.rs` and fails if it differs from the committed one, so a change of
  a table makes the check fail until the file is regenerated (and the new
  statements proved). The generator also refuses a table whose doc comment
  (the value it names) is not the one it knows, and checks that `A`, `B`,
  `C` of `L6.v` are the entries of `LN2_SPLIT`. Proved is the bound the
  chapter uses, `u²(1 + u)`, not that each entry is the nearest
  double-double (the unit test of the crate checks that, bit for bit,
  against two oracles); the largest error is `0.385u²` (`LN_C[29]`,
  numerical). `INV_LN2_64` carries no claim and is not stated.
* **C5, overflow.** If `RN(δ e)`, the sum or the product overflows, IEEE 754
  returns `+∞` and `β = +∞`, so the bound holds; that step is argued on paper,
  not in Rocq.
* **The zero operand** of the safe range (`x_h = 0`, hence `x_l = 0`, result
  exactly `0`) is not covered by the theorems; it is immediate.
* **Step E** of Chapter 11.2 (`finish`) returns `(z_h, z_l)` unchanged when
  both are finite, which the magnitude bounds give; that reading of the code
  is not mechanized.

## Formal proofs in the literature

* Muller & Rideau, "Formalization of double-word arithmetic, and comments on
  'Tight and rigorous error bounds for basic building blocks of double-word
  arithmetic'", ACM TOMS 48(1), article 9 (2022), doi:10.1145/3484514.
  Table 1 lists the bounds they proved in Coq with Flocq (`FLX_exp p`: an
  unlimited exponent range, so the results hold "provided that underflows
  and overflows do not occur"): DWPlusFP `2u²`, AccurateDWPlusDW
  `3u² + 13u³`, DWTimesFP3 `2u²`, DWTimesDW3 `4u²`, DWDivFP3 `3u²`,
  DWDivDW2 `15u² + 56u³` (A1, A2, M1, M2, D1 and D2 of Chapter 11.2). The
  paper gives the location of their Coq development; it is not rechecked
  here.
* Lefèvre, Louvet, Muller, Picot & Rideau, "Accurate calculation of
  Euclidean norms using double-word arithmetic", ACM TOMS 49(1), article 1
  (2023), doi:10.1145/3568672. Theorem 3.6 (SQRTDWtoDW, Algorithm R,
  `(25/8)u²`, "no overflow or underflow") is certified in Coq with Flocq;
  Remarks 3.9 and 3.10 argue, in their supplementary material, that
  overflow cannot occur and underflow is impossible or harmless.
* Joldes, Muller & Popescu, "Tight and rigorous error bounds for basic
  building blocks of double-word arithmetic", ACM TOMS 44(2) (2017),
  doi:10.1145/3121432: the algorithms and the paper proofs.

What the proofs here add: the binary64 statement with subnormals on the
whole safe range for M3, M1, D1 and R (the underflow of the low-order steps
is a case of each proof), rechecked by `check.sh` with mutations. What they
do not cover: A1, A2, M2 and D2 rest on the proofs of Muller & Rideau in the
unlimited-exponent model only.

**Lemma L6** is proved in two parts: the arithmetic of `e_ln2` for any real
`L` within `2⁻¹⁵⁷` of `A + B + C` (Rocq + Flocq), and `|A + B + C − ln 2| ≤
2⁻¹⁵⁷` (`ln2_split`, the `interval` tactic of Coq Interval at 300 bits; the
gap is about `2⁻¹⁵⁷·³`).

## How the proofs are built

Gappa proves the error of the computation in one binade of each operand, with
an unbounded exponent (`float<53,ne>`), in two cases: step 2 (the FMA that
forms the low part) does not underflow (`*_normal.g`), or it does
(`*_underflow.g`, where the rounding error is absolute, at most `2⁻¹⁰⁷⁵`,
that is `2⁻¹¹⁵` after scaling). Gappa writes a certificate in Rocq; Rocq
checks it. The file `rocq/M3.v` then reduces the binary64 statement over the
whole safe range to these two cases: they scale the operands by powers of two
(rounding to 53 bits commutes with that), prove that every other rounding is
of a normal number, take the exactness of the 2Prod error term from Flocq
(`mult_error_FLT`) and that of the Fast2Sum from Flocq (`Fast2Sum_correct`).
`rocq/Lemmas.v` holds the facts shared by M1, D1 and R (error bounds below a
power of two, the binary64 grid near 1, Sterbenz for either sign, exact small
differences, the scaling of a rounding with underflow, the scaling of an
operand to one binade). `tools/mkunfold.sh` generates, for each certificate, the tactic that unfolds
its definitions (their names depend on the Gappa version).

Gappa's rewriting hints (`a -> b;`) are **hypotheses** of its certificates
(`Hypothesis a1 : ...` in the generated file): Gappa does not prove them. The
Rocq files discharge each one by `ring` before using the certificate. The
mutant `m3-no-factor-2-stale-hint` shows why it matters: with a false hint,
Gappa alone accepts a wrong algorithm, and only the Rocq side rejects it.

R follows the pattern of M3 with an even scaling, `x_h = 4ᵏ m`, `1 ≤ m < 4`:
Gappa proves the scaled bound (one Newton step: the roundings of steps 2 and
3 plus `(√x − s_h)²/(2 s_h)`; the hints, which involve `√`, are discharged in
Rocq with `sqrt_sqrt`) in four cases, `ρ₂` rounded or exact (a sum of two
binary64 numbers below `2⁻¹⁰²²` is exact) times `s_ℓ` normal or
underflowing. `ρ₁ = x_h − s_h²` is exact by Flocq's `sqrt_error_FLX_N`, and
below `2⁻¹⁰²²` it is `0`, since it is a multiple of `2⁻¹⁰⁴` after scaling.
The constant `25/8` is nearly attained: a targeted search finds `3.11u²`
(`mutants/counterexamples.py`).

M1 is proved in Rocq + Flocq (`m1_core`): scaled to `1 ≤ |m| < 2`,
`1 ≤ |y| ≤ 2`, the error is the rounding error `e` of step 2, of
`v = c_l1 + x_l y`, and `P = |m y| ∈ [1, 4)`. If `P ≥ 2`, `|v| ≤ 4u` gives
`|e| ≤ 2u²` and `|x y| ≥ 1`. If `P < 2` and `|v| ≤ 2u`, `|e| ≤ u²`. If
`P < 2` and `|v| > 2u`, `|e| ≤ 2u²` suffices when `|x y| ≥ 1`; otherwise
`P < 1/(1 − u)`, `v` lies within `u(P − 1) < u²P` of the binary64 number
`±2u`, and rounding to nearest is at least that close. Gappa reached only
`2u²(1 + 2⁻³⁷)` here because it bounds the rounding error by the half-ulp
alone, without the nearest representable number.

D1 is proved in Rocq + Flocq without Gappa: with the tools' hints and
dichotomies Gappa 1.8.3 stalls near `4.3u²`, because the bound `3u²` rests on
where the low-order term falls in its binade. `rocq/D1.v` scales both
operands to `[1, 2)` and splits on `|w2|` (the exact remainder `x_h − t_h y`
plus `x_l`, scaled): below `u`, in `[u, 2u)` (the tight case, where the
argument needs `|x| ≥ 1` after scaling or else `|x_h| = 1` and
`|x_l| ≤ u/2`), and at least `2u` (which forces `|x_h/y| ≥ 1`, and where the
divisor's scaled value `1`, `1 + 2u` or at least `1 + 4u` is used). The
remainder is exact by Flocq's `div_error_FLX`, and below `2⁻¹⁰²²` by an
argument on multiples of `2⁻¹⁰⁷⁴`; `δ_h` by Sterbenz. The roundings of `δ`
and `t_ℓ` may underflow in the safe range; the scaled core accepts
"rounding to 53 bits, or an absolute error at most `2⁻¹¹⁵`", and the
binary64 theorem derives that, so the final statement has no such
abstraction.

The real-arithmetic steps use `nra` with the hypotheses cleared down to the
ones each step needs: without that, `nra` is slow (minutes) when Micromega's
cache (`.nra.cache`, written next to the files) is empty, as it is in a fresh
`_build/`.

C5 is proved directly in Rocq with Flocq's error bounds; Gappa was not needed
there (the statement is linear in `e` with two unbounded parameters, which
suits Rocq better than interval reasoning).

## Trust base and correspondence with the code

Trusted: the Rocq kernel (with its virtual machine and its primitive 63-bit
integers, whose specifications `PrimInt63.*`/`Uint63Axioms.*` appear among
the assumptions of `L6.v` and `Taylor.v` because Coq Interval computes with
them; its primitive floats are not used), the
axioms of Rocq's real numbers (plus classical logic), Flocq's definition of rounding and the Gappa support library's
definitions, and the standard library's definitions of `exp`, `ln`, `sin`,
`atan` and `sum_f_R0` (the statements of `Taylor.v` use them; Coquelicot
appears only in the proofs). For `Tables.v`, the generator `tools/gen_tables.py`
is trusted to decode each bit pattern of `tables.rs` to its rational (with
Python's exact `float.as_integer_ratio`) and to name the value of each
table; the decoding could be moved into Rocq with Flocq's `b64_of_bits`. The Gappa binary is not trusted: its
certificates are checked.

The proofs are about the algorithms **as transcribed** in `m3_steps`,
`m1_steps` and `c5_steps`, whose comments name the lines of `src/dd.rs` and
`src/kernels.rs`. That the Rust code performs these binary64 operations (each
`+`, `-`, `*`, `/` rounded to nearest even, `mul_add` a single rounding, no
contraction by the compiler) is checked by review, and the exact-rational
tests of the crate remain the bridge between the code and the model.

## Mutants

| Mutant | Change | Rejected by | Counterexample |
|---|---|---|---|
| `m3-bound-2.5u2` | M3 claims `2.5u²` | Gappa | error `2.90u²` |
| `m3-no-factor-2` | step 2 of M3 without the factor 2 (hint kept true) | Gappa | error `≈ 9·10¹⁵ u²` |
| `m3-no-factor-2-stale-hint` | same, hint left false | Rocq (`ring` on the hint) | same |
| `m1-bound-1.5u2` | M1 claims `1.5u²` (`M1_K = 3/2`) | Rocq (needs `M1_K ≥ 2`) | error `1.55u²` |
| `m1-no-cl1` | step 2 of M1 without the 2Prod error term | Rocq (the proof script no longer applies) | error `≈ 7·10¹⁵ u²` |
| `r-bound-3u2` | R claims `3u²` | Gappa | error `3.11u²` |
| `r-no-xl` | step 2 of R without `x_l` | Gappa | error `≈ 4.5·10¹⁵ u²` |
| `d1-bound-2.5u2` | D1 claims `2.5u²` (`D1_K = 5/2`) | Rocq (needs `D1_K ≥ 3`) | error `2.69u²` |
| `d1-no-xl` | step 2 of D1 without `x_l` | Rocq (the proof script no longer applies) | error `≈ 7·10¹⁵ u²` |
| `s-bound-half` | Lemma S claims `u²\|a_h\|/2` (`S_K = 1/2`) | Rocq (needs `S_K ≥ 1 + 2⁻⁹`) | error `0.98u²\|a_h\|` |
| `s-no-al` | step 2 of A1 without `a_ℓ` | Rocq (the proof script no longer applies) | error `≈ 9·10¹⁵ u²\|a_h\|` |
| `l6-bound-quarter` | L6 claims `u²\|e L\|/4` (`L6_K = 1/4`) | Rocq (needs `L6_K ≥ 1 + 2⁻⁴⁰`) | `e = 1523`: `0.48u²` (numerical, 120 digits of `ln 2`) |
| `l6-no-q` | L6 without the 2Prod error `q` | Rocq (the proof script no longer applies) | `e = 544`: `695u²` (numerical) |
| `ln2-158` | `\|A + B + C − ln 2\| ≤ 2⁻¹⁵⁸` (false: the gap is `2⁻¹⁵⁷·³`) | Rocq (Coq Interval cannot prove it) | the gap itself (numerical, 120 digits) |
| `exp-bound-2^-112` | E3 claims `2⁻¹¹²\|P\|` | Coq Interval (the final inequality fails) | `r = −0.005 43`: `2⁻¹¹¹·⁶\|P\|` (numerical, 120 digits) |
| `exp-terms-10` | E3 with 10 terms | Coq Interval | `r = −0.005 43`: `45u²\|P\|` (numerical) |
| `expm1-bound-0.75` | M1 claims `0.75·2⁻¹¹⁴\|P\|` | Coq Interval | `r = −1/64`: `0.0031u²\|P\|` (`0.79·2⁻¹¹⁴`, numerical) |
| `expm1-terms-12` | M1 with 12 terms | Coq Interval | `r = −1/64`: `2.8u²\|P\|` (numerical) |
| `ln-bound-2^-115` | L4 claims `2⁻¹¹⁵\|L\|` | Coq Interval | `z = −0.0218`: `0.0023u²\|L\|` (`0.59·2⁻¹¹⁴`, numerical) |
| `ln-terms-19` | L4 with 19 terms | Coq Interval | `z = −0.0218`: `0.11u²\|L\|` (numerical) |
| `ln-tail-1` | the tail bound without `1/(1 − ζ)` (the chapter's first wording), `ζ²⁰/21·\|z\|` | Rocq (needs `LN_TAIL ≥ 1/(1 − ζ)`) | `z = −0.0218`: the tail is `1.0213` times that bound (numerical) |
| `sin-bound-2^-123` | S2 claims `2⁻¹²³\|sin r\|` | Coq Interval | `r = 0.7854`: `7.8·10⁻⁶u²` (`0.51·2⁻¹²²`, numerical) |
| `sin-terms-13` | S2 with 13 terms | Coq Interval | `r = 0.7854`: `0.012u²` (numerical) |
| `sinhalf-bound-0.9e-3` | `sin(r/2)` claims `0.9·10⁻³u²` | Coq Interval | `h = 0.3927`: `0.97·10⁻³u²` (numerical) |
| `sinhalf-terms-10` | `sin(r/2)` with 10 terms | Coq Interval | `h = 0.3927`: `3.8u²` (numerical) |
| `atan-bound-2^-125` | T1 claims `2⁻¹²⁵\|atan t\|` | Coq Interval | `t = 1/64`: `2.9·10⁻⁶u²` (`2⁻¹²⁴·⁴`, numerical) |
| `atan-terms-8` | T1 with 8 terms | Coq Interval | `t = 1/64`: `0.013u²` (numerical) |
| `tables-K-quarter` | every table entry within `u²/4` | Coq Interval (the first entry above `u²/4`, `EXP2_64_4`, fails) | `LN_C[29]`: `0.385u²` (numerical) |
| `tab-hi-ulp` | `tables.rs`: `EXP2_64[5].hi` one ulp larger | staleness check, then Coq Interval | error `1.7·10¹⁶ u²` (numerical) |
| `tab-lo-sign` | `tables.rs`: the sign of `ATAN_C[143].lo` flipped | staleness check, then Coq Interval | error `1.2·10¹⁶ u²` (numerical) |
| `tab-meaning` | `tables.rs`: the comment of `EXP2_64` names `2^(j/32)` | the generator | — |
| `tab-l6-c` | `L6.v`: `C` differs from `LN2_SPLIT[2]` | the generator | — |
| `c5-inflate-1` | `INFLATE = 1` | Rocq (needs `INFLATE ≥ 1 + 8u`) | `n = 527222` |
| `c5-underflow-0` | `UNDERFLOW = 0` | Rocq (needs `UNDERFLOW ≥ 3η/u`) | `n = 1`, `e = 0` |
| `c5-terms-n+2` | `a = (n + 2)u` | Rocq (the proof script no longer applies) | `n = 1`, `e = 1` |

The inputs of the counterexamples are in `mutants/counterexamples.py`.
