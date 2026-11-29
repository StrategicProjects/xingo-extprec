//! # Chapter 11.10, continued — Algorithm E″: a probabilistic bound of the error by random solves
//!
//! **Not a certificate.** Unlike Algorithms E and E′, whose results hold on
//! every run, the result of this chapter holds except on an event of small,
//! stated probability (task FE4, `xingo-extprec#4`; review FE4R).
//!
//! ## Purpose
//! Algorithm E (the parent chapter) proves a bound of `‖x̃ − A⁻¹b‖∞` with
//! `n` solves, quadratic in `n` for sparse systems with dense inverses;
//! Algorithm E′ (the previous chapter) needs `β < 1` through comparison
//! matrices, which fails for most general sparse systems of order ≳ 200
//! (measured, decision D-0163). Algorithm E″ bounds the same error with a
//! **fixed number of solves, independent of `n`** — `2k + 2` by default,
//! `k = 16` — by solving with **random** right-hand sides.
//!
//! **What kind of statement this is.** Not a theorem about every run, and
//! not an estimate either: a theorem about a *probability*. For every `A`
//! that does not depend on the random draws, and **whatever** the solve
//! returns, the probability that Algorithm E″ reports a bound and the bound
//! is false is at most `δ̂` ([`ProbabilisticErrorBound::failure_probability`],
//! at most the `δ` asked for; default `2⁻⁴⁰ ≈ 9.1 · 10⁻¹³`). The
//! probability is over the draws. Two hypotheses are not proved and
//! cannot be: that the draws are independent and uniform (they come from a
//! seeded pseudo-random generator, SplitMix64: an idealization, the one of
//! every randomized algorithm; for one fixed seed there is no probability
//! at all), and that `A` was not built against the seed (the default seed
//! is public; pass a fresh one when that matters). The probability is
//! **joint**: `P(bounded and false) ≤ δ̂`, not `P(false | bounded)`; for a
//! singular `A` every bounded result is false, and has probability at most
//! `δ̂`.
//!
//! *The seed.* The same seed gives the same draws in every call. So an `A`
//! built knowing the seed can defeat the bound on every run (for `n > k`,
//! take its smallest singular direction orthogonal to the `k` draws; review
//! FE4R built one of order 17 against the default seed: bounded with `μ =
//! 21.4` where `‖A⁻¹‖₂ ≥ 1.07 · 10⁹`), and a sequence of calls whose
//! matrices depend on the outcomes of earlier calls with the same seed is
//! not covered — not even by a union bound, since the matrices are then
//! not independent of the draws. Calls with distinct fresh seeds are
//! independent in the model, so the probability that some of `m` such calls
//! is bounded and false is at most `m δ̂` (union bound); seeds `s` and `s + 0x9E37_79B9_7F4A_7C15`
//! give the same stream shifted by one output, so derive seeds otherwise.
//! `δ < 2⁻⁶⁴` is refused (*invalid options*): the draws are a function of
//! a 64-bit seed, and a probability below `2⁻⁶⁴` would be a statement
//! about the ideal model only. An estimator of the
//! norm of `A⁻¹` (Hager, Higham) gives a *lower* bound of what it
//! estimates, with no probability attached; this is an *upper* bound with
//! one.
//!
//! *Why randomness is needed.* A method that sees `A⁻¹` only through `k <
//! n` solves `y_i = A⁻¹ z_i` cannot bound `‖A⁻¹‖` deterministically:
//! `A⁻¹ + λ w vᵀ` with `v ⊥ z_1, …, z_k` answers the same for every `λ`.
//! A deterministic cheap bound has to use the *entries* (Algorithm E′, the
//! definiteness tests of Rump); with right-hand sides drawn independently
//! of `A`, no fixed `v` can stay orthogonal to them — with a probability
//! that Lemma A below quantifies.
//!
//! ## Notation
//! As in the parent chapter: `F` the `f64` numbers, `u = 2⁻⁵³`, `▽`/`△`
//! the directed roundings of Chapter 11.9, `mag(X) = max{|x| : x ∈ X}`.
//! `‖·‖₂` is the Euclidean norm of a vector and the spectral norm of a
//! matrix; `σ_min(A)` the smallest singular value (`0` iff `A` is
//! singular), so `‖A⁻¹‖₂ = 1/σ_min(A)` for a nonsingular `A`. `G = {(2m + 1
//! − 2⁵²) · 2⁻⁵³ : m = 0, …, 2⁵² − 1}` is the *grid*: the centres of the
//! `2⁵²` cells of width `2⁻⁵²` that tile `[−½, ½]`; each point is an `f64`
//! exactly (an odd integer below `2⁵³` times a power of two). `C = [−½,
//! ½]ⁿ` is the unit cube, `η = √n · 2⁻⁵³`. `k` is the number of samples,
//! `t > 0` the threshold, `δ` the failure probability asked for. A vector
//! `y` is *real*: an `f64` vector, or a double-double one whose components
//! are the exact sums `h_j + ℓ_j`.
//!
//! ## Two lemmas
//! **Lemma W (the witness inequality).** Let `u ∈ ℝⁿ` be a unit vector with
//! `‖Aᵀu‖₂ = σ_min(A)` (a left singular vector of the smallest singular
//! value: it exists for every square `A`, singular or not). For any real
//! `z`, `y` and `s = A y − z`: `|uᵀz| ≤ σ_min(A) ‖y‖₂ + ‖s‖₂`.
//!
//! *Proof.* `uᵀz = uᵀ(A y − s) = (Aᵀu)ᵀ y − uᵀs`; Cauchy–Schwarz on each
//! term, `‖u‖₂ = 1`. ∎
//!
//! So a sample `z` that is *not* nearly orthogonal to `u` — `|uᵀz| ≥ t` —
//! and a solve good enough that `‖s‖₂ < t` force `σ_min(A) ≥ (t −
//! ‖s‖₂)/‖y‖₂ > 0`. The solve may be anything: the inequality holds for
//! every real `y`.
//!
//! **Lemma A (anti-concentration on the grid).** Let `u` be a fixed unit
//! vector and `z` have independent components, uniform on `G`. Then
//! `P(|uᵀz| < t) ≤ p(t)`, for either of
//!
//! * (A1) `p(t) = 2√2 (t + η)` — **depends on Ball's theorem, cited, not
//!   proved here**;
//! * (A2) `p(t) = 1 − (1 − 12 (t + η)²)² / 3` when `12 (t + η)² ≤ 1`, and
//!   `p(t) = 1` otherwise — elementary.
//!
//! *Proof.* (a) *Coupling.* Let `c` be uniform on `C` (continuous) and `z`
//! the centre of the cell of the grid `Gⁿ` that contains `c` (cell
//! boundaries have probability zero). Then the components of `z` are
//! independent and uniform on `G` — the law assumed — and `w = c − z ∈
//! [−2⁻⁵³, 2⁻⁵³]ⁿ`, so `|uᵀw| ≤ ‖u‖₁ 2⁻⁵³ ≤ √n ‖u‖₂ 2⁻⁵³ = η`. Hence
//! `|uᵀz| < t` implies `|Y| < t + η` for `Y = uᵀc`, and `P(|uᵀz| < t) ≤
//! P(|Y| < τ)` with `τ = t + η`.
//! (b) *(A1).* For a unit `u`, the density of `Y` at `s` is the
//! `(n − 1)`-dimensional volume of the section `C ∩ {x : uᵀx = s}` (Fubini
//! in an orthonormal basis whose first vector is `u`; `C` has volume 1).
//! By Brunn's theorem its `(n − 1)`-th root is concave on its support, and
//! it is even since `C = −C`, so it is largest at `s = 0`; by Ball's
//! theorem (Ball, 1986) every central section of `C` has volume at most
//! `√2` (for `n = 1` the density is `1`). So the density of `Y` is at most
//! `√2` and `P(|Y| < τ) ≤ 2√2 τ`.
//! (c) *(A2).* With `c_j` uniform on `[−½, ½]`, `E c_j² = 1/12`, `E c_j⁴ =
//! 1/80`, and odd moments vanish. So `E Y² = Σ u_j²/12 = 1/12` and `E Y⁴ =
//! Σ_j u_j⁴/80 + 3 Σ_{j≠l} u_j² u_l²/144 = 3/144 − (3/144 − 1/80) Σ u_j⁴ ≤
//! 3/144`. Paley–Zygmund: for `θ ∈ [0, 1]`, `E Y² = E[Y² 1{Y² ≤ θ E Y²}] +
//! E[Y² 1{Y² > θ E Y²}] ≤ θ E Y² + (E Y⁴ · P(Y² > θ E Y²))^{1/2}`
//! (Cauchy–Schwarz), so `P(Y² > θ E Y²) ≥ (1 − θ)² (E Y²)² / E Y⁴ ≥ (1 −
//! θ)²/3`. With `θ = 12 τ² ≤ 1`, `P(|Y| < τ) ≤ P(Y² ≤ θ E Y²) ≤ 1 − (1 −
//! 12τ²)²/3`. Otherwise `p = 1` is trivial. ∎
//!
//! (A1) is far stronger — `p → 0` with `t`, where (A2) never falls below
//! `2/3` — and is the default ([`AntiConcentration::Ball`]): with `k = 16`
//! and `δ = 2⁻⁴⁰` it allows `t ≈ 0.0625`, where (A2) needs `k ≥ 69` for
//! the same `δ` at any `t`. (A2) is there for whoever wants a statement that
//! rests on nothing cited ([`AntiConcentration::PaleyZygmund`]). Without
//! Ball, the elementary density bound `1/max_j |u_j| ≤ √n` (condition on
//! the other components) gives `2√n τ`, useless for large `n`.
//!
//! ## Algorithm E″
//! Input: a square `A ∈ F^{n×n}` (compressed rows), the enclosure `[r] ∋ A
//! x̃ − b` (from `residual` or `residual_of_dd`), a *solve* `s ↦ ≈ A⁻¹ s`
//! in `f64` (a closure: the FTRAN of the caller's LU, as for `polish`), and
//! the options `k`, `δ`, the seed, `refine`, `first_order_correction` and
//! the form of Lemma A ([`ProbabilisticBoundOptions`]). Output: a
//! [`ProbabilisticErrorBound`].
//!
//! E″0. \[Checks.\] `A` satisfies the invariants of its type, else a
//!      **panic** in every build (as in E′0). `A` square and `[r]` of its
//!      order, else `VerifyError::Dimension`. If `k = 0` or `δ` is not in
//!      `[2⁻⁶⁴, 1)`: *invalid options*. If some `[r_i]` is empty: *not finite*.
//!      If `n = 0`: bounded, every bound `0`, `μ = 0`, `δ̂ = 0`, no solve.
//! E″1. \[Threshold.\] `η̂ ← △(√n · 2⁻⁵³)`; `P̂(t) ← sup(p̂(t)ᵏ)` in
//!      `Interval`, `p̂(t)` the formula of Lemma A evaluated in `Interval`
//!      with `η̂` and an `f64` upper bound of `2√2` (and `p̂ = 1` for (A2)
//!      when `12(t + η̂)² ≤ 1` is not certain). Bisection over `f64` on
//!      `[0, 1]`, 64 halvings, keeping `P̂(lo) ≤ δ < P̂(hi)`: `t ← lo`, `δ̂
//!      ← P̂(t)`. If `t = 0`: *invalid options* (`δ` unreachable with `k`
//!      samples).
//! E″2. \[Samples.\] For `i = 1, …, k`: draw `z ∈ Gⁿ` (below); `h ← z`,
//!      `solve(h)`; if some `h_j` is not finite: *not finite*. If `refine`:
//!      `c ← RN(z − A h)` (double-double residual, not rigorous: it only
//!      chooses `y`), `solve(c)`; if every `c_j` and `fl(h_j + c_j)` is
//!      finite, `y ← h ⊕ c` (the `dd + f64` addition), else `y ← h`.
//!      `[s] ← residual_of_dd(A, y, z)` (Algorithm V, `[s_j] ∋ (A y − z)_j`);
//!      `ν_i ← N₂(mag [s])`, `ω_i ← N₂(△(|h_j| + |ℓ_j|))` (`N₂` below). If
//!      `ν_i` or `ω_i` is not finite: *not finite*. If not `ν_i < t`:
//!      *residual too large*, stop. `μ_i ← sup([ω_i] / ([t] − [ν_i]))`;
//!      if `μ_i` is not finite (the quotient overflows: `‖A⁻¹‖₂` near or
//!      above `2¹⁰²⁴ t`, e.g. `A = [10⁻³⁰⁸]`): *not finite*.
//! E″3. \[Correction, optional.\] If `first_order_correction` and every
//!      `mid([r_j])` is finite: `d ← solve(mid [r])`, refined as in E″2 when
//!      `refine` (with `mid [r]` for `z`); if a component is not finite, `d ←
//!      0`. `[ρ] ← [r] − residual_of_dd(A, d, 0)`. Otherwise `d ← 0`, `[ρ] ←
//!      [r]`.
//! E″4. \[Bounds.\] `μ ← max_i μ_i`; `R ← N₂(mag [r])`, `γ ← N₂(mag [ρ])`;
//!      `ε₂ ← min(sup(N₂(|d|) + μγ), sup(μ R))`; `ε_p ← min(sup(△(|h_p| +
//!      |ℓ_p|) + μγ), sup(μ R), ε₂)` for `d_p = h_p + ℓ_p`; `ε ← max_p ε_p`.
//!      If `ε₂` or `ε` is not finite: *not finite*. Otherwise *bounded*.
//!
//! *The draws.* SplitMix64 (Steele, Lea & Flood 2014), one stream seeded
//! with the option `seed`; each component takes one output `x`: `m ← x ≫
//! 12` (52 bits), `z_j ← (2m + 1 − 2⁵²) · 2⁻⁵³`, exact in `f64`. Under the
//! model "the outputs are independent and uniform", the `z_j` are
//! independent and uniform on `G`, as Lemma A assumes.
//!
//! *`N₂`.* For nonnegative `v_j`: `M ← max_j v_j`; `N₂ = 0` if `M = 0`,
//! `+∞` if `M = +∞`, otherwise `△(M · √(Σ_j △(△(v_j / M)²)))` with the sum
//! rounded upward and `√` the upper endpoint of `Interval::sqrt`. Each
//! operation is rounded upward and monotone, so `N₂ ≥ ‖v‖₂`; the scaling by
//! `M` keeps the squares away from overflow and underflow of the large
//! terms (a term that underflows is rounded up, never lost).
//!
//! **Theorem E″.** Let the `kn` components drawn in E″2 be independent and
//! uniform on `G`, and let `A` be fixed independently of them. For
//! **every** solve (any function, even one that depends on the draws) and
//! every `[r]`, with probability at least `1 − δ̂` the following holds: if
//! Algorithm E″ ends *bounded*, then `A` is nonsingular, `‖A⁻¹‖₂ ≤ μ`,
//! and for every `b` and `x̃` with `A x̃ − b ∈ [r]` componentwise, `x* =
//! A⁻¹ b` satisfies `‖x̃ − x*‖₂ ≤ ε₂`, `‖x̃ − x*‖∞ ≤ ε` and `|x̃_p − x*_p| ≤
//! ε_p` for every `p`.
//!
//! *Proof.* (i) *The bad event.* Fix `u` as in Lemma W; it depends on `A`
//! only. Let `B` be the event "`|uᵀz_i| < t` for every `i`". The `z_i` are
//! independent and independent of `u`, so by Lemma A `P(B) ≤ p(t)ᵏ`. `t`
//! is a function of `n` and the options only (E″1), not of the draws. And
//! `p(t)ᵏ ≤ δ̂`: `p̂(t)` is an `Interval` evaluation of the formula of
//! Lemma A with every operand an enclosure of the real one (`η ≤ η̂`, `2√2
//! ≤` the constant used; for (A2), `p̂ = 1 ≥ p` when the test is not
//! certain), and `p ↦ pᵏ` is monotone on `[0, 1]`, so by (I1) `δ̂ ≥
//! p(t)ᵏ`. Hence `P(B) ≤ δ̂`, and the bisection only chooses `t`.
//! (ii) *Off `B`, the norm.* Off `B`, some `i` has `|uᵀz_i| ≥ t`. Its `y`
//! is a real vector (every component a finite `f64` or the exact sum of two:
//! E″2 refuses a non-finite `h` and keeps a refinement only when its sum is
//! finite). `s = A y − z` lies in `[s]` (V1), so `‖s‖₂ ≤ N₂(mag [s]) =
//! ν_i`, and `‖y‖₂ ≤ ω_i` since `|h_j + ℓ_j| ≤ |h_j| + |ℓ_j|`. Lemma W: `t ≤
//! σ_min ω_i + ν_i`, and `ν_i < t` (E″2 refuses otherwise), so `σ_min ≥ (t −
//! ν_i)/ω_i > 0` (and `ω_i > 0`). So `A` is nonsingular and `‖A⁻¹‖₂ =
//! 1/σ_min ≤ ω_i/(t − ν_i) ≤ μ_i ≤ μ` — the quotient in `Interval`, whose
//! denominator `[t] − [ν_i]` has a positive lower end because `ν_i < t` are
//! `f64` (I1, I3). We do not know which `i`; the maximum covers all.
//! (iii) *Off `B`, the error.* `A e = A x̃ − b = r ∈ [r]` with `e = x̃ − x*`,
//! so `e = A⁻¹ r` and `‖e‖₂ ≤ μ ‖r‖₂ ≤ μ R`. For the real `d` of E″3 (zero,
//! or the finite components it kept), `e − d = A⁻¹(r − A d)`, and `r − A d`
//! lies in `[ρ]`: `[r_j] − [(A d)_j]` contains every difference of an
//! element of `[r_j]` and the exact `(A d)_j` (V1 for `residual_of_dd` with
//! `b = 0`, then I1). So `‖e − d‖₂ ≤ μ γ`, hence `‖e‖₂ ≤ ‖d‖₂ + μγ` and
//! `|e_p| ≤ |d_p| + |e_p − d_p| ≤ |d_p| + ‖e − d‖₂ ≤ |d_p| + μγ`; also `|e_p|
//! ≤ ‖e‖₂`. Each bound of E″4 is the `sup` of an `Interval` evaluation of
//! one of these, so each holds, and so does their minimum; `‖e‖∞ = max_p
//! |e_p| ≤ ε`. ∎
//!
//! Nothing in the proof depends on how `y` or `d` was obtained: a wrong,
//! noisy or adversarial solve can only make some `ν_i ≥ t` (no bound) or
//! the bound loose, never raise the probability of a false bound above
//! `δ̂` (invariant E1″). An exactly singular `A` has `σ_min = 0`; Lemma W
//! then gives `|uᵀz_i| ≤ ν_i < t` for every `i` of a run that ends
//! bounded, i.e. the run is inside `B`: **a singular `A` is reported
//! bounded with probability at most `δ̂`** (invariant E2″).
//!
//! **Where each rounding is.**
//!
//! | quantity | computed as | enclosed by |
//! |---|---|---|
//! | `z_i` | integer arithmetic, then an exact scaling | exact: a point of `G` |
//! | `y_i`, `d` | the solve, refined in double-double, no bound | nothing needed: the proof holds for every real `y`, `d` |
//! | `A y_i − z_i`, `A d` | `residual_of_dd` (Algorithm V, V4–V7) | (V1) |
//! | `ν_i`, `ω_i`, `R`, `γ` | `N₂`, upward | each operation `△`, monotone |
//! | `t − ν_i`, `ω_i/(t − ν_i)` | `Interval` | (I1), (I3) |
//! | `p(t)`, `δ̂` | `Interval` on enclosures of `η`, `2√2` | (I1) and monotonicity |
//! | `ε₂`, `ε_p`, `ε` | `Interval`, then `min`/`max` of upper bounds | (I1) |
//!
//! **How tight, and when it fails.** *Inferred, then measured in the
//! report of task FE4:* `μ ≈ max_i ‖A⁻¹ z_i‖₂ / t`, and `E ‖A⁻¹ z‖₂² =
//! ‖A⁻¹‖_F²/12`, so `μ/‖A⁻¹‖₂` lies roughly between `1/(√12 t)` and `√n/(√12
//! t)` — about 4.6 to 4.6√n with the defaults. The error bound is `|d_p| +
//! μγ`, and `γ`, the residual of the correction, is of the order of `u κ
//! ‖r‖` without refinement (`u² κ²` with), so the second term is of second
//! order: the bound follows `|d|`, which is the error to first order,
//! until `μγ` reaches `|e_p|` — the small components of `e`, and very
//! ill-conditioned `A`. Without the correction the bound is `μ ‖r‖₂`, the
//! factor above times `‖A⁻¹‖₂ ‖r‖₂ / ‖e‖₂`. It fails (*residual too large*)
//! when `‖A y − z‖₂ ≥ t` for some sample: a backward stable solve leaves
//! `‖s‖₂ ≈ c u κ ‖z‖₂` with `‖z‖₂ ≈ √(n/12)`, so without refinement it
//! fails near `κ ≈ t/(u √n)`; the refinement moves that by orders of
//! magnitude.
//!
//! **Cost.** `k (1 + refine) + (1 + refine)` calls of `solve` (default `k =
//! 16`, refinement on: 34), whatever `n`; `2k + 1` (with refinement) double
//! double residuals `O(nnz(A))` each, and one more for `A d`; `O(kn)` for
//! the draws and the norms; memory `O(n)` beyond the residuals. So the cost
//! grows like that of a solve — linear in `nnz(L) + nnz(U)` for a sparse
//! LU — not like the `n` solves of Algorithm E.
//!
//! ## Invariants
//! (E1″) *False with probability at most `δ̂`.* Under the hypotheses of
//!       Theorem E″, whatever the closure. Checked against exact rationals
//!       with adversarial closures (no false bound is expected at `δ̂ ≤
//!       2⁻⁴⁰`), and *calibrated*: with a large `δ` and a matrix built so
//!       that `B` is likely, the frequency of a false `μ` over many seeds
//!       is nonzero and below `δ̂`.
//! (E2″) *Singular.* An exactly singular `A` is bounded with probability at
//!       most `δ̂` (proof above; checked).
//! (E3″) *Shape.* Bounded ⇔ `ε` finite ⇔ every `ε_p` finite; then `0 ≤
//!       ε_p ≤ ε ≤ ε₂`, `0 ≤ μ < ∞`, `0 ≤ δ̂ ≤ δ`, `t > 0`. Not bounded ⇒
//!       `ε = ε₂ = μ = +∞` and every `ε_p = +∞` (a `debug_assert!`).
//! (E4″) *Deterministic.* The same bits for the same data, options (seed
//!       included) and closure, if the closure is a function of its
//!       argument (see (E4) of the parent chapter for `xingo_sparse::Lu`).
//!
//! ## References
//! K. Ball, "Cube slicing in ℝⁿ", Proc. Amer. Math. Soc. 97 (1986) 465–473
//! — central sections of the unit cube have volume at most `√2`; used only
//! by (A1). The original was not read (the publisher's site refuses
//! automated downloads); the statement was checked, in review FE4R,
//! against two later papers that quote it with the same normalization: J.
//! Melbourne & C. Roberto, arXiv:2109.03946, Theorem 1 (`C_n = [−½, ½]ⁿ`,
//! every unit `a` and every `t`: `|C_n ∩ {⟨x, a⟩ = t}|_{n−1} ≤ √2`), and
//! G. Livshyts, G. Paouris & P. Pivovarov, arXiv:1507.07949, §1 (the
//! density of `⟨X, θ⟩`, `X` uniform on `[−½, ½]ⁿ`, is at most `√2`).
//! Brunn's concavity principle (any text on the Brunn–Minkowski
//! inequality). R. E. A. C. Paley & A. Zygmund (1932) for
//! the second-moment inequality, reproved above. N. Halko, P.-G. Martinsson
//! & J. A. Tropp, "Finding structure with randomness", SIAM Review 53
//! (2011), §4.3 — the same device (`‖B‖ ≤ 10√(2/π) max_i ‖B ω_i‖` with
//! probability `1 − 10⁻ʳ` for Gaussian `ω_i`), and J. D. Dixon, SIAM J.
//! Numer. Anal. 20 (1983) — **both cited from memory**; nothing here uses
//! their constants. N. J. Higham, *Accuracy and Stability of Numerical
//! Algorithms*, 2nd ed. (2002), ch. 15 (condition estimators are lower
//! bounds) — cited from memory. G. L. Steele, D. Lea & C. H. Flood, "Fast
//! splittable pseudorandom number generators", OOPSLA 2014 (SplitMix64).
//! The proofs of Lemmas W, A (except Ball's theorem) and of Theorem E″ are
//! this chapter's, from (K2), (V1) and (I1)–(I3) only; reviewed
//! independently in task FE4R.

use xingo_sparse::CsrMatrix;

use super::{VerifyError, dimension, residual_dd, residual_of_dd, upper};
use crate::dd::DoubleDouble;
use crate::interval::{Interval, add_up, div_up, mul_up};

/// Which form of Lemma A (Chapter 11.10, Algorithm E″) bounds the
/// probability that one sample is nearly orthogonal to the worst direction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum AntiConcentration {
    /// (A1) `2√2 (t + η)`: rests on Ball's theorem on sections of the cube
    /// (cited, not proved in the chapter). The default.
    Ball,
    /// (A2) `1 − (1 − 12(t + η)²)²/3`: Paley–Zygmund, elementary and proved
    /// in the chapter, but never below `2/3` per sample — it needs `k ≳ 69`
    /// samples for `δ = 2⁻⁴⁰`.
    PaleyZygmund,
}

/// The parameters of Algorithm E″ (Chapter 11.10, "Algorithm E″").
/// `#[non_exhaustive]`: build it from [`ProbabilisticBoundOptions::default`]
/// and set the fields.
#[derive(Clone, Copy, Debug, PartialEq)]
#[non_exhaustive]
pub struct ProbabilisticBoundOptions {
    /// `k`, the number of random right-hand sides (default 16).
    pub samples: usize,
    /// `δ`, the largest probability of a false bound accepted, in `[2⁻⁶⁴,
    /// 1)` (default `2⁻⁴⁰ ≈ 9.1 · 10⁻¹³`). The bound reports the `δ̂ ≤ δ`
    /// it actually proves. Below `2⁻⁶⁴` the options are invalid: the draws
    /// are a function of a 64-bit seed.
    pub failure_probability: f64,
    /// The seed of the generator of the right-hand sides (default a fixed
    /// constant, so that runs are reproducible). The probability is over
    /// the seed: when `A` might have been built against the default, pass
    /// a fresh one. The same seed gives the same draws in every call: an
    /// `A` whose smallest singular direction is orthogonal to the `k`
    /// draws of the default seed (computable by anyone, for `n > k`) gets
    /// a false bound on every run; and a sequence of calls whose matrices
    /// depend on earlier outcomes is not covered by the theorem unless
    /// each call has its own fresh seed. Seeds `s` and `s +
    /// 0x9E37_79B9_7F4A_7C15` give the same stream shifted by one output.
    pub seed: u64,
    /// Refine each solve once in double-double (one more solve each;
    /// default `true`).
    pub refine: bool,
    /// Step E″3: subtract `d ≈ A⁻¹ mid([r])` before bounding (one or two
    /// more solves; default `true`). Without it the bound is `μ ‖r‖₂`.
    pub first_order_correction: bool,
    /// The form of Lemma A (default [`AntiConcentration::Ball`]).
    pub anti_concentration: AntiConcentration,
}

impl Default for ProbabilisticBoundOptions {
    fn default() -> Self {
        Self {
            samples: 16,
            failure_probability: f64::from_bits((1023 - 40) << 52),
            seed: u64::from_le_bytes(*b"xingoFE4"),
            refine: true,
            first_order_correction: true,
            anti_concentration: AntiConcentration::Ball,
        }
    }
}

/// Why Algorithm E″ stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ProbabilisticOutcome {
    /// The bounds were reported. The probability, over the draws, of the
    /// event "reported **and** false" is at most
    /// [`ProbabilisticErrorBound::failure_probability`] (Theorem E″); this
    /// is not the probability that a bound already reported is false (for
    /// a singular `A` every reported bound is false, and such a report has
    /// probability at most `δ̂`).
    Bounded,
    /// Some sample had `‖A y − z‖₂ ≥ t`: the solve is not accurate enough
    /// for `A` (or `A` is singular, or the solve is not one of `A`).
    ResidualTooLarge,
    /// A solve, a residual enclosure or a bound was not finite.
    NotFinite,
    /// `samples = 0`, `failure_probability` outside `[2⁻⁶⁴, 1)`, or no
    /// threshold `t > 0` reaches it with this many samples.
    InvalidOptions,
}

/// The outcome of Algorithm E″. **A probabilistic bound**: see
/// [`forward_error_bound_probabilistic`].
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub struct ProbabilisticErrorBound {
    /// Why it stopped.
    pub outcome: ProbabilisticOutcome,
    /// `ε ≥ ‖x − x*‖∞` (`+∞` unless bounded).
    pub norm_inf: f64,
    /// `ε₂ ≥ ‖x − x*‖₂`, `ε ≤ ε₂` (`+∞` unless bounded).
    pub norm_2: f64,
    /// `ε_p ≥ |x_p − x*_p|`, `0 ≤ ε_p ≤ ε` (all `+∞` unless bounded).
    pub componentwise: Vec<f64>,
    /// `μ ≥ ‖A⁻¹‖₂` (`+∞` unless bounded).
    pub inverse_norm_2: f64,
    /// `δ̂`: the probability, over the draws, that the outcome is
    /// [`ProbabilisticOutcome::Bounded`] **and** some bound is false is at
    /// most this — a joint probability, not one conditional on the outcome
    /// (`≤` the `δ` asked for; `0` for `n = 0`; `1` when not bounded — no
    /// claim). For a singular `A` every bounded result is false. The `δ`
    /// asked for must be at least `2⁻⁶⁴`
    /// ([`ProbabilisticBoundOptions::failure_probability`]).
    pub failure_probability: f64,
    /// `t`, the threshold of step E″1 (`0` when it was not reached).
    pub threshold: f64,
    /// Calls of `solve`.
    pub solves: usize,
}

impl ProbabilisticErrorBound {
    /// The outcome is [`ProbabilisticOutcome::Bounded`].
    pub fn is_bounded(&self) -> bool {
        self.outcome == ProbabilisticOutcome::Bounded
    }

    /// No bound: every bound `+∞`, no claim (invariant E3″).
    fn refused(outcome: ProbabilisticOutcome, n: usize, threshold: f64, solves: usize) -> Self {
        Self {
            outcome,
            norm_inf: f64::INFINITY,
            norm_2: f64::INFINITY,
            componentwise: vec![f64::INFINITY; n],
            inverse_norm_2: f64::INFINITY,
            failure_probability: 1.0,
            threshold,
            solves,
        }
    }

    /// Invariant E3″, for the `δ` asked for.
    fn check_invariants(&self, delta: f64) -> Result<(), &'static str> {
        if self.is_bounded() {
            if !(self.norm_inf.is_finite() && self.norm_inf >= 0.0 && self.norm_inf <= self.norm_2)
            {
                return Err("E3″: bounded with ε infinite, negative or above ε₂");
            }
            if !self.norm_2.is_finite() || self.inverse_norm_2.is_nan() || self.inverse_norm_2 < 0.0
            {
                return Err("E3″: bounded with ε₂ or μ not finite");
            }
            if !(self.failure_probability >= 0.0 && self.failure_probability <= delta) {
                return Err("E3″: δ̂ outside [0, δ]");
            }
            if !self
                .componentwise
                .iter()
                .all(|&c| c >= 0.0 && c <= self.norm_inf)
            {
                return Err("E3″: some ε_p outside [0, ε]");
            }
        } else if self.norm_inf.is_finite()
            || self.norm_2.is_finite()
            || self.inverse_norm_2.is_finite()
            || self.componentwise.iter().any(|c| c.is_finite())
        {
            return Err("E3″: a finite bound without an outcome Bounded");
        }
        Ok(())
    }
}

/// SplitMix64 (Steele, Lea & Flood 2014): the generator of the draws.
struct SplitMix64(u64);

impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A point of the grid `G`: `(2m + 1 − 2⁵²) · 2⁻⁵³` with `m` the top
    /// 52 bits of one output.
    fn grid(&mut self) -> f64 {
        let m = self.next() >> 12;
        // |2m + 1 − 2⁵²| < 2⁵²: the conversion and the scaling are exact.
        let k = i64::try_from(2 * m + 1).expect("below 2⁵³") - (1_i64 << 52);
        #[allow(clippy::cast_precision_loss)] // exact: |k| < 2⁵³
        let z = k as f64 * f64::from_bits((1023 - 53) << 52);
        z
    }
}

/// `N₂` of the chapter: an upper bound of the Euclidean norm of the
/// nonnegative `v` (NaN read as `+∞`).
fn norm2_up(v: impl Iterator<Item = f64> + Clone) -> f64 {
    let m = v.clone().fold(0.0_f64, |m, x| m.max(upper(x)));
    if m == 0.0 || m.is_infinite() {
        return m;
    }
    let sum = v.fold(0.0_f64, |s, x| {
        let q = div_up(upper(x), m);
        add_up(s, mul_up(q, q))
    });
    upper(mul_up(m, Interval::point(sum).sqrt().sup()))
}

/// `√2`, rounded up: the `f64` nearest to `√2` lies above it (`√2 =
/// 1.41421356237309504880…`, `SQRT_2 = 1.41421356237309514547…`).
const SQRT_2_UP: f64 = core::f64::consts::SQRT_2;

/// `P̂(t) = sup(p̂(t)ᵏ)` of step E″1.
fn failure_bound(t: f64, eta: f64, k: usize, form: AntiConcentration) -> f64 {
    let tau = Interval::point(t) + eta;
    let p = match form {
        AntiConcentration::Ball => tau * (2.0 * SQRT_2_UP),
        AntiConcentration::PaleyZygmund => {
            let w = 1.0 - tau.square() * 12.0;
            if w.inf() >= 0.0 {
                1.0 - w.square() / 3.0
            } else {
                Interval::point(1.0)
            }
        }
    };
    let p =
        Interval::new(p.inf().max(0.0), upper(p.sup()).min(1.0)).unwrap_or(Interval::point(1.0));
    let mut acc = Interval::point(1.0);
    if p.sup() >= 1.0 {
        return 1.0; // pᵏ ≤ 1, and `k` may be large
    }
    for _ in 0..k {
        acc *= p;
        if acc.sup() == 0.0 {
            break;
        }
    }
    upper(acc.sup())
}

/// Step E″1: `(t, δ̂)`, `t = 0` when no positive threshold reaches `δ`.
fn threshold(n: usize, k: usize, delta: f64, form: AntiConcentration) -> (f64, f64) {
    // `n as f64` rounds to nearest; one step up is an upper bound of `n`.
    #[allow(clippy::cast_precision_loss)]
    let n_up = (n as f64).next_up();
    let eta = mul_up(
        Interval::point(n_up).sqrt().sup(),
        f64::from_bits((1023 - 53) << 52),
    );
    let (mut lo, mut hi) = (0.0_f64, 1.0_f64);
    if failure_bound(lo, eta, k, form) > delta {
        return (0.0, 1.0);
    }
    for _ in 0..64 {
        let mid = f64::midpoint(lo, hi);
        if mid <= lo || mid >= hi {
            break;
        }
        if failure_bound(mid, eta, k, form) <= delta {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    (lo, failure_bound(lo, eta, k, form))
}

/// Steps E″2 and E″3: `x ← solve(x)`, refined once against `rhs` when
/// `refine`. `None` if the first solve is not finite.
fn solve_refined(
    a: &CsrMatrix<f64>,
    rhs: &[f64],
    solve: &mut dyn FnMut(&mut [f64]),
    refine: bool,
    solves: &mut usize,
) -> Result<Option<Vec<DoubleDouble>>, VerifyError> {
    let mut h = rhs.to_vec();
    solve(&mut h);
    *solves += 1;
    if !h.iter().all(|v| v.is_finite()) {
        return Ok(None);
    }
    let mut y: Vec<DoubleDouble> = h.iter().map(|&v| DoubleDouble::from_f64(v)).collect();
    if refine {
        // Not rigorous: it only chooses `y`.
        let mut c: Vec<f64> = residual_dd(a, &y, rhs)?.iter().map(|v| v.hi()).collect();
        if c.iter().all(|v| v.is_finite()) {
            solve(&mut c);
            *solves += 1;
            if c.iter()
                .zip(&h)
                .all(|(&cj, &hj)| cj.is_finite() && (hj + cj).is_finite())
            {
                for (yj, &cj) in y.iter_mut().zip(&c) {
                    *yj = *yj + cj;
                }
            }
        }
    }
    // Proof of Theorem E″, (ii): `y` is real.
    debug_assert!(y.iter().all(|v| v.hi().is_finite() && v.lo().is_finite()));
    Ok(Some(y))
}

/// `△(|h| + |ℓ|) ≥ |h + ℓ|`.
fn abs_up(y: DoubleDouble) -> f64 {
    add_up(y.hi().abs(), y.lo().abs())
}

/// Algorithm E″: from `r ∋ A x − b` (from [`super::residual`] or
/// [`super::residual_of_dd`]) and a solve (`s ← ≈ A⁻¹ s`, `f64`, the FTRAN
/// of an LU, as for [`super::polish`]), a **probabilistic** bound of `x −
/// A⁻¹b` (Theorem E″ of Chapter 11.10): over the random right-hand sides
/// drawn from `opts.seed`, the probability that the result is
/// [`ProbabilisticOutcome::Bounded`] **and** some bound is false — `A`
/// singular, `‖A⁻¹‖₂ > inverse_norm_2`, or for some `x`, `b` with `A x − b ∈
/// r`, `‖x − A⁻¹b‖∞ > norm_inf`, `‖x − A⁻¹b‖₂ > norm_2` or `|x_p −
/// (A⁻¹b)_p| > componentwise[p]` — is at most `failure_probability`, for
/// every `A` chosen independently of the seed and **whatever** `solve`
/// returns.
///
/// **This is not the theorem of [`super::forward_error_bound`] and
/// [`super::forward_error_bound_lu`]**, whose certificates hold on every
/// run. It assumes ideal random draws (the generator is SplitMix64, seeded)
/// and an `A` not built against the seed. In exchange it costs `2k + 2`
/// solves by default (`k = 16`: 34), whatever `n`, against `n` to `2n` for
/// [`super::forward_error_bound`]. The probability is joint, not
/// conditional on the outcome, and repeating with fresh seeds until a call
/// is bounded costs `m δ̂` after `m` calls (union bound); see
/// [`ProbabilisticBoundOptions::seed`] for what the seed implies.
///
/// ```
/// use xingo_extprec::verify::{
///     ProbabilisticBoundOptions, forward_error_bound_probabilistic, residual,
/// };
/// use xingo_sparse::CsrMatrix;
///
/// // [[2, 1], [1, 3]] x = (1, 1): x* = (2/5, 1/5), not representable.
/// let a = CsrMatrix::from_raw_parts(2, vec![0, 2, 4], vec![0, 1, 0, 1],
///     vec![2.0, 1.0, 1.0, 3.0]).unwrap();
/// let (b, x) = ([1.0, 1.0], [0.4, 0.2]);
/// let mut solve = |c: &mut [f64]| {
///     let (p, q) = (c[0], c[1]);
///     c[0] = (3.0 * p - q) / 5.0;
///     c[1] = (2.0 * q - p) / 5.0;
/// };
/// let r = residual(&a, &x, &b).unwrap();
/// let e = forward_error_bound_probabilistic(
///     &a, &r, &mut solve, &ProbabilisticBoundOptions::default()).unwrap();
/// assert!(e.is_bounded() && e.failure_probability < 1e-12);
/// assert!(e.norm_inf < 1e-16 && e.solves == 34);
/// ```
///
/// # Errors
/// [`VerifyError::Dimension`] if `a` is not square or `r` does not have
/// one entry per row.
///
/// # Panics
/// If `a` violates the invariants of its type (`CsrMatrix::check_invariants`),
/// in release builds too.
pub fn forward_error_bound_probabilistic(
    a: &CsrMatrix<f64>,
    r: &[Interval],
    solve: &mut dyn FnMut(&mut [f64]),
    opts: &ProbabilisticBoundOptions,
) -> Result<ProbabilisticErrorBound, VerifyError> {
    use ProbabilisticOutcome::{Bounded, InvalidOptions, NotFinite};
    // E″0.
    if let Err(e) = a.check_invariants() {
        panic!("forward_error_bound_probabilistic: `a` violates the invariants of its type: {e}");
    }
    dimension(a.n_rows(), a.n_cols())?;
    let n = a.n_rows();
    dimension(n, r.len())?;
    let delta = opts.failure_probability;
    // `2⁻⁶⁴`: the seed has 64 bits (the chapter, "The seed").
    if opts.samples == 0 || !(delta >= f64::from_bits((1023 - 64) << 52) && delta < 1.0) {
        return Ok(ProbabilisticErrorBound::refused(InvalidOptions, n, 0.0, 0));
    }
    if r.iter().any(|x| x.is_empty()) {
        return Ok(ProbabilisticErrorBound::refused(NotFinite, n, 0.0, 0));
    }
    if n == 0 {
        return Ok(ProbabilisticErrorBound {
            outcome: Bounded,
            norm_inf: 0.0,
            norm_2: 0.0,
            componentwise: Vec::new(),
            inverse_norm_2: 0.0,
            failure_probability: 0.0,
            threshold: 0.0,
            solves: 0,
        });
    }
    let bound = bound(a, r, solve, opts)?;
    debug_assert!(
        bound.check_invariants(delta).is_ok(),
        "{:?}: {bound:?}",
        bound.check_invariants(delta)
    );
    Ok(bound)
}

/// Steps E″1–E″4 for checked data.
#[allow(clippy::neg_cmp_op_on_partial_ord)] // `!(ν < t)` refuses a NaN too
fn bound(
    a: &CsrMatrix<f64>,
    r: &[Interval],
    solve: &mut dyn FnMut(&mut [f64]),
    opts: &ProbabilisticBoundOptions,
) -> Result<ProbabilisticErrorBound, VerifyError> {
    use ProbabilisticOutcome::{Bounded, InvalidOptions, NotFinite, ResidualTooLarge};
    let n = a.n_rows();
    let k = opts.samples;
    // E″1.
    let (t, delta_hat) = threshold(n, k, opts.failure_probability, opts.anti_concentration);
    if !(t > 0.0) {
        return Ok(ProbabilisticErrorBound::refused(InvalidOptions, n, 0.0, 0));
    }
    // E″2.
    let mut rng = SplitMix64(opts.seed);
    let mut solves = 0_usize;
    let mut mu = 0.0_f64;
    let mut z = vec![0.0; n];
    for _ in 0..k {
        for zj in &mut z {
            *zj = rng.grid();
        }
        let Some(y) = solve_refined(a, &z, solve, opts.refine, &mut solves)? else {
            return Ok(ProbabilisticErrorBound::refused(NotFinite, n, t, solves));
        };
        let s = residual_of_dd(a, &y, &z)?;
        let nu = norm2_up(s.iter().map(|x| x.mag()));
        let omega = norm2_up(y.iter().map(|&v| abs_up(v)));
        if !(nu.is_finite() && omega.is_finite()) {
            return Ok(ProbabilisticErrorBound::refused(NotFinite, n, t, solves));
        }
        if !(nu < t) {
            return Ok(ProbabilisticErrorBound::refused(
                ResidualTooLarge,
                n,
                t,
                solves,
            ));
        }
        let mu_i =
            upper((Interval::point(omega) / (Interval::point(t) - Interval::point(nu))).sup());
        if !mu_i.is_finite() {
            // `Interval::point(μ)` below panics on `+∞` (review FE4R, C1).
            return Ok(ProbabilisticErrorBound::refused(NotFinite, n, t, solves));
        }
        mu = mu.max(mu_i);
    }
    // E″3.
    let mut d = vec![DoubleDouble::from_f64(0.0); n];
    let mut rho = r.to_vec();
    if opts.first_order_correction {
        let mid: Vec<f64> = r.iter().map(|x| x.mid()).collect();
        if mid.iter().all(|v| v.is_finite())
            && let Some(dc) = solve_refined(a, &mid, solve, opts.refine, &mut solves)?
        {
            let zero = vec![0.0; n];
            let ad = residual_of_dd(a, &dc, &zero)?;
            rho = r.iter().zip(&ad).map(|(&ri, &adi)| ri - adi).collect();
            d = dc;
        }
    }
    // E″4.
    let big_r = norm2_up(r.iter().map(|x| x.mag()));
    let gamma = norm2_up(rho.iter().map(|x| x.mag()));
    let plain = upper((Interval::point(mu) * big_r).sup());
    let second = upper((Interval::point(mu) * gamma).sup());
    let d_norm = norm2_up(d.iter().map(|&v| abs_up(v)));
    let eps_2 = upper(add_up(d_norm, second)).min(plain);
    let componentwise: Vec<f64> = d
        .iter()
        .map(|&dp| upper(add_up(abs_up(dp), second)).min(plain).min(eps_2))
        .collect();
    let eps = componentwise.iter().fold(0.0_f64, |m, &x| m.max(x));
    if !(eps.is_finite() && eps_2.is_finite()) {
        return Ok(ProbabilisticErrorBound::refused(NotFinite, n, t, solves));
    }
    Ok(ProbabilisticErrorBound {
        outcome: Bounded,
        norm_inf: eps,
        norm_2: eps_2,
        componentwise,
        inverse_norm_2: mu,
        failure_probability: delta_hat,
        threshold: t,
        solves,
    })
}

#[cfg(test)]
#[allow(clippy::float_cmp)] // exact comparisons are the subject
mod tests {
    use super::*;

    #[test]
    fn grid_points_are_centres_of_cells() {
        let mut g = SplitMix64(1);
        for _ in 0..10_000 {
            let z = g.grid();
            assert!(z > -0.5 && z < 0.5);
            // `(z + ½) · 2⁵²` is a half-integer, exactly.
            let w = (z + 0.5) * f64::from_bits((1023 + 52) << 52);
            assert_eq!(w - w.floor(), 0.5);
        }
    }

    #[test]
    fn norm2_up_bounds_the_norm() {
        let v = [3.0, 4.0];
        let n = norm2_up(v.iter().copied());
        assert!((5.0..5.0 + 1e-14).contains(&n));
        assert_eq!(norm2_up([0.0, 0.0].iter().copied()), 0.0);
        assert_eq!(
            norm2_up([1.0, f64::INFINITY].iter().copied()),
            f64::INFINITY
        );
        assert_eq!(norm2_up([1.0, f64::NAN].iter().copied()), f64::INFINITY);
        // No overflow of the squares.
        let big = norm2_up([1e300, 1e300].iter().copied());
        assert!(big.is_finite() && big >= 1e300 * core::f64::consts::SQRT_2);
        // A tiny term is rounded up, never lost.
        assert!(norm2_up([1.0, 1e-300].iter().copied()) > 1.0);
    }

    #[test]
    fn threshold_reaches_delta_and_no_more() {
        let opts = ProbabilisticBoundOptions::default();
        let (t, d) = threshold(1000, 16, opts.failure_probability, AntiConcentration::Ball);
        assert!(t > 0.06 && t < 0.0626, "t = {t}");
        assert!(d <= opts.failure_probability && d > 0.5 * opts.failure_probability);
        // (A2) cannot reach 2⁻⁴⁰ with 16 samples; it can with 80.
        let (t, _) = threshold(
            1000,
            16,
            opts.failure_probability,
            AntiConcentration::PaleyZygmund,
        );
        assert_eq!(t, 0.0);
        let (t, d) = threshold(
            1000,
            80,
            opts.failure_probability,
            AntiConcentration::PaleyZygmund,
        );
        assert!(t > 0.0 && d <= opts.failure_probability, "t = {t}, δ̂ = {d}");
    }

    #[test]
    fn a_certain_failure_returns_at_once() {
        // `p = 1`: no `k` multiplications (review FE4R, C6); this would
        // take hours without the early exit.
        assert_eq!(
            failure_bound(0.5, 0.0, usize::MAX, AntiConcentration::PaleyZygmund),
            1.0
        );
        assert_eq!(
            failure_bound(0.9, 0.0, usize::MAX, AntiConcentration::Ball),
            1.0
        );
    }

    #[test]
    fn the_constant_is_an_upper_bound_of_root_two() {
        // SQRT_2² > 2 exactly: (s² − 2) by an exact product.
        let s = SQRT_2_UP;
        let (p, e) = crate::eft::two_prod(s, s);
        assert!(p > 2.0 || (p == 2.0 && e > 0.0));
    }
}
