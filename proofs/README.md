# Machine-checked proofs for `xingo-extprec`

This directory holds proofs, checked by the Rocq prover, of some error bounds
stated in the chapters of `xingo-extprec` (issue xingo-extprec#2). It is not
part of the published crate (`exclude` in `Cargo.toml`), and none of the
tools below is a dependency of the crate: they are needed only to recheck the
proofs.

## Recheck everything

```sh
crates/extprec/proofs/check.sh
```

The script (about 2.5 min on an Apple M-series laptop) regenerates the Gappa
certificates, checks every Rocq file, checks that the theorems rest on no
assumption besides the standard axioms of Rocq's real numbers, runs every
**mutant** (a wrong constant or a wrong step) and requires each one to be
rejected, and finally evaluates concrete counterexamples to the mutated
statements in exact rational arithmetic. It exits with a non-zero status if a
proof fails, a mutant is accepted or a counterexample does not refute its
mutant. Scratch files go to `proofs/_build/` (git-ignored).

In the mirror, the workflow `.github/workflows/proofs.yml` runs the same
script in a job of its own (Ubuntu 24.04, pinned tool versions, the opam
root cached): on pushes and pull requests that touch `proofs/`,
`src/dd.rs`, `src/eft.rs` or `src/kernels.rs`, weekly, and on demand.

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
| `dot2_err`, step C5 (11.5) | `rocq/C5.v` | `(n + 3)u / (1 − (2n + 5)u) · e + nη/2 ≤ β` for the `β` computed by `result_with_bound`; `a`, `1 − 2a`, `δ` exact or bounded by `2⁵²` | `n` integer, `1 ≤ n`, `n + 3 < 2⁵²`; `e` real, `e ≥ 0` |

Notes.

* **M1** was first proved with Gappa only as `2u²(1 + 2⁻³⁷)`; the exact
  `2u²` is proved in Rocq (`m1_core`, below), underflow included. Muller &
  Rideau had proved `2u²` in Coq with an unlimited exponent range.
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
the assumptions of `L6.v` because Coq Interval computes with them), the
axioms of Rocq's real numbers (plus classical logic), Flocq's definition of rounding and the Gappa support library's
definitions. The Gappa binary is not trusted: its certificates are checked.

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
| `c5-inflate-1` | `INFLATE = 1` | Rocq (needs `INFLATE ≥ 1 + 8u`) | `n = 527222` |
| `c5-underflow-0` | `UNDERFLOW = 0` | Rocq (needs `UNDERFLOW ≥ 3η/u`) | `n = 1`, `e = 0` |
| `c5-terms-n+2` | `a = (n + 2)u` | Rocq (the proof script no longer applies) | `n = 1`, `e = 1` |

The inputs of the counterexamples are in `mutants/counterexamples.py`.
