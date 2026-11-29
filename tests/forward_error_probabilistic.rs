//! The falsification tests of Algorithm E″
//! (`verify::forward_error_bound_probabilistic`, Chapter 11.10, Theorem
//! E″; task FE4, issue xingo-extprec#4). **The bound is probabilistic**:
//! Theorem E″ allows a false bound with probability at most `δ̂ ≤ 2⁻⁴⁰`
//! with the default options, so a single false bound here is treated as a
//! defect (the chance of seeing one in these tests is below `10⁻⁸`).
//!
//! * small systems against exact rationals (`dashu`): random dense ones
//!   with `κ` up to `10¹⁴`, Hilbert and Vandermonde matrices, sparse ones,
//!   with `x̃` in `f64` and polished, next to Algorithms E and E′ on the
//!   same data;
//! * spoiled solves (noisy, scaled, garbage, another matrix's, zero);
//! * exactly singular matrices, never bounded;
//! * the **calibration** of the probability: with a large `δ` and a matrix
//!   built so that the bad event is likely, the bound of `‖A⁻¹‖₂` is false
//!   at a nonzero frequency below `δ̂` — the probability is real;
//! * a proptest: the bound never lies below the exact error.
//!
//! `campaign_*` (ignored; `cargo test -p xingo-extprec --release --test
//! forward_error_probabilistic -- --ignored --nocapture`) print the tables
//! of the report of FE4: ratio bound / true error per family, and the
//! growth of the cost in `n` against Algorithm E.

#![allow(clippy::disallowed_methods)] // L2.4: libm in tests, never as a reference (clippy.toml)
#![allow(clippy::float_cmp)] // exact comparisons are the subject
#![allow(clippy::cast_precision_loss)] // small indices as f64
#![allow(clippy::too_many_lines)]
#![allow(clippy::needless_range_loop)] // index notation of the dense references
#![allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)] // quantile positions

use std::time::Instant;

use dashu_ratio::RBig;
use proptest::prelude::*;
use xingo_extprec::verify::{
    AntiConcentration, FactorBoundOptions, ForwardErrorBound, ForwardErrorOptions, PolishOptions,
    ProbabilisticBoundOptions, ProbabilisticErrorBound, ProbabilisticOutcome, VerifyError,
    forward_error_bound, forward_error_bound_lu, forward_error_bound_probabilistic, polish,
    residual, residual_of_dd,
};
use xingo_extprec::{DoubleDouble, Interval};
use xingo_sparse::{CscMatrix, CsrMatrix, Lu, LuFactor, LuOptions, SparseVec};

type Dd = DoubleDouble;

// ---------------------------------------------------------------------
// Exact arithmetic and dense matrices
// ---------------------------------------------------------------------

fn q(x: f64) -> RBig {
    RBig::try_from(x).expect("a finite f64")
}

fn qd(x: Dd) -> RBig {
    q(x.hi()) + q(x.lo())
}

fn zero() -> RBig {
    RBig::from(0)
}

fn abs(x: RBig) -> RBig {
    if x < zero() { -x } else { x }
}

#[derive(Clone, Debug)]
struct Dense {
    n: usize,
    a: Vec<f64>,
}

impl Dense {
    fn at(&self, i: usize, j: usize) -> f64 {
        self.a[i * self.n + j]
    }

    fn csr(&self) -> CsrMatrix<f64> {
        let n = self.n;
        let mut ptr = vec![0];
        let (mut idx, mut val) = (Vec::new(), Vec::new());
        for i in 0..n {
            for j in 0..n {
                let v = self.at(i, j);
                if v != 0.0 {
                    idx.push(u32::try_from(j).expect("small"));
                    val.push(v);
                }
            }
            ptr.push(idx.len());
        }
        CsrMatrix::from_raw_parts(n, ptr, idx, val).expect("a valid matrix")
    }

    fn csc(&self) -> CscMatrix<f64> {
        self.csr().to_csc()
    }

    fn transpose(&self) -> Self {
        let n = self.n;
        Self {
            n,
            a: (0..n * n).map(|k| self.at(k % n, k / n)).collect(),
        }
    }

    /// `A⁻¹ b` in rational arithmetic; `None` if `A` is singular.
    fn exact_solve(&self, b: &[f64]) -> Option<Vec<RBig>> {
        let n = self.n;
        let mut m: Vec<Vec<RBig>> = (0..n)
            .map(|i| {
                let mut row: Vec<RBig> = (0..n).map(|j| q(self.at(i, j))).collect();
                row.push(q(b[i]));
                row
            })
            .collect();
        for k in 0..n {
            let p = (k..n).find(|&i| m[i][k] != zero())?;
            m.swap(k, p);
            for i in 0..n {
                if i != k && m[i][k] != zero() {
                    let f = m[i][k].clone() / m[k][k].clone();
                    for j in k..=n {
                        let t = f.clone() * m[k][j].clone();
                        m[i][j] -= t;
                    }
                }
            }
        }
        Some((0..n).map(|i| m[i][n].clone() / m[i][i].clone()).collect())
    }
}

/// A dense LU with partial pivoting in `f64`: the solves that produce `x̃`
/// and the closures of the algorithms.
struct DenseLu {
    n: usize,
    lu: Vec<f64>,
    perm: Vec<usize>,
}

impl DenseLu {
    fn new(a: &Dense) -> Self {
        let n = a.n;
        let mut lu = a.a.clone();
        let mut perm: Vec<usize> = (0..n).collect();
        for k in 0..n {
            let p = (k..n)
                .max_by(|&i, &j| lu[i * n + k].abs().total_cmp(&lu[j * n + k].abs()))
                .expect("a row");
            perm.swap(k, p);
            for j in 0..n {
                lu.swap(k * n + j, p * n + j);
            }
            for i in k + 1..n {
                lu[i * n + k] /= lu[k * n + k];
                for j in k + 1..n {
                    lu[i * n + j] -= lu[i * n + k] * lu[k * n + j];
                }
            }
        }
        Self { n, lu, perm }
    }

    fn solve(&self, s: &mut [f64]) {
        let n = self.n;
        let mut y: Vec<f64> = self.perm.iter().map(|&p| s[p]).collect();
        for i in 0..n {
            for j in 0..i {
                y[i] -= self.lu[i * n + j] * y[j];
            }
        }
        for i in (0..n).rev() {
            for j in i + 1..n {
                y[i] -= self.lu[i * n + j] * y[j];
            }
            y[i] /= self.lu[i * n + i];
        }
        s.copy_from_slice(&y);
    }
}

/// A deterministic xorshift generator (independent of the one under test).
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn unit(&mut self) -> f64 {
        (self.next() >> 11) as f64 / (1_u64 << 53) as f64
    }

    fn sym(&mut self) -> f64 {
        2.0 * self.unit() - 1.0
    }

    fn spread(&mut self, spread: f64) -> f64 {
        let v = self.sym() * 10f64.powf(spread * self.sym());
        if v == 0.0 { 1.0 } else { v }
    }
}

// ---------------------------------------------------------------------
// Families
// ---------------------------------------------------------------------

fn sparse_random(n: usize, density: f64, spread: f64, rng: &mut Rng) -> Dense {
    let mut a = vec![0.0; n * n];
    for i in 0..n {
        for j in 0..n {
            if i == j || rng.unit() < density {
                a[i * n + j] = rng.spread(spread);
            }
        }
    }
    Dense { n, a }
}

/// Dense `U Σ Vᵀ` by random reflectors, singular values 1 to `1/κ`.
fn dense_kappa(n: usize, kappa: f64, rng: &mut Rng) -> Dense {
    let mut a = vec![0.0; n * n];
    for i in 0..n {
        let t = if n > 1 {
            i as f64 / (n - 1) as f64
        } else {
            0.0
        };
        a[i * n + i] = kappa.powf(-t);
    }
    for _side in 0..2 {
        for _ in 0..3 {
            let v: Vec<f64> = (0..n).map(|_| rng.sym()).collect();
            let vv: f64 = v.iter().map(|x| x * x).sum();
            for j in 0..n {
                let dot: f64 = (0..n).map(|i| v[i] * a[i * n + j]).sum();
                let f = 2.0 * dot / vv;
                for i in 0..n {
                    a[i * n + j] -= f * v[i];
                }
            }
            let mut t = vec![0.0; n * n];
            for i in 0..n {
                for j in 0..n {
                    t[j * n + i] = a[i * n + j];
                }
            }
            a = t;
        }
    }
    Dense { n, a }
}

/// `fl(1/(i + j + 1))`: the stored matrix is the rounded one.
fn hilbert(n: usize) -> Dense {
    Dense {
        n,
        a: (0..n * n)
            .map(|k| 1.0 / ((k / n + k % n + 1) as f64))
            .collect(),
    }
}

/// `x_i^j` with `x_i = i/(n − 1)` (equispaced in `[0, 1]`).
fn vandermonde(n: usize) -> Dense {
    let x = |i: usize| i as f64 / (n.max(2) - 1) as f64;
    Dense {
        n,
        a: (0..n * n)
            .map(|k| x(k / n).powi(i32::try_from(k % n).expect("small")))
            .collect(),
    }
}

/// Integers in `−9..=9`, the last row the sum of the first two.
fn integers_singular(n: usize, rng: &mut Rng) -> Dense {
    let mut a: Vec<f64> = (0..n * n)
        .map(|_| f64::from(u8::try_from(rng.next() % 19).expect("small")) - 9.0)
        .collect();
    for j in 0..n {
        a[(n - 1) * n + j] = a[j] + a[n + j];
    }
    Dense { n, a }
}

fn rhs(n: usize, rng: &mut Rng) -> Vec<f64> {
    (0..n).map(|_| rng.spread(2.0)).collect()
}

// ---------------------------------------------------------------------
// The check, and the statistics
// ---------------------------------------------------------------------

/// Theorem E″ against the exact error `e` (`None`: `A` singular) and the
/// shape of invariant E3″.
fn check(b: &ProbabilisticErrorBound, e: Option<&[RBig]>, what: &str) -> Result<(), String> {
    if b.is_bounded() {
        let Some(e) = e else {
            return Err(format!("{what}: bounded without a solution: {b:?}"));
        };
        if !(b.norm_inf.is_finite() && b.norm_inf <= b.norm_2 && b.norm_2.is_finite()) {
            return Err(format!("{what}: E3″: {b:?}"));
        }
        if !(b.failure_probability >= 0.0 && b.failure_probability < 1e-12) {
            return Err(format!("{what}: δ̂ = {:e}", b.failure_probability));
        }
        let mut largest = zero();
        let mut sq = zero();
        for (p, (ep, &bp)) in e.iter().zip(&b.componentwise).enumerate() {
            let ep = abs(ep.clone());
            if !(0.0..=b.norm_inf).contains(&bp) {
                return Err(format!("{what}: E3″, ε_{p} = {bp:e}, ε = {:e}", b.norm_inf));
            }
            if ep > q(bp) {
                return Err(format!(
                    "{what}: FALSE BOUND |e_{p}| = {:e} > ε_{p} = {bp:e} ({b:?})",
                    ep.to_f64().value()
                ));
            }
            sq += ep.clone() * ep.clone();
            largest = largest.max(ep);
        }
        if largest > q(b.norm_inf) {
            return Err(format!("{what}: FALSE BOUND ‖e‖∞ > ε = {:e}", b.norm_inf));
        }
        if sq > q(b.norm_2) * q(b.norm_2) {
            return Err(format!("{what}: FALSE BOUND ‖e‖₂ > ε₂ = {:e}", b.norm_2));
        }
    } else if b.norm_inf != f64::INFINITY
        || b.norm_2 != f64::INFINITY
        || b.inverse_norm_2 != f64::INFINITY
        || b.componentwise.iter().any(|&c| c != f64::INFINITY)
    {
        return Err(format!(
            "{what}: E3″, finite bounds without an outcome Bounded"
        ));
    }
    Ok(())
}

fn norm_f64(e: &[RBig]) -> f64 {
    e.iter()
        .map(|v| abs(v.clone()))
        .max()
        .unwrap_or_else(zero)
        .to_f64()
        .value()
}

/// Ratios bound / true error and counts over a family.
#[derive(Default)]
struct Stats {
    runs: usize,
    bounded: usize,
    too_large: usize,
    ratio_p: Vec<f64>,
    /// E″ without the correction: `μ ‖r‖₂ / ‖e‖∞`.
    ratio_p0: Vec<f64>,
    /// `μ / ‖A⁻¹ v‖₂` for the power-iteration `v` (an upper bound of the
    /// overestimation of `‖A⁻¹‖₂` by `μ`).
    ratio_mu: Vec<f64>,
    e_cert: usize,
    ratio_e: Vec<f64>,
    lu_cert: usize,
    ratio_lu: Vec<f64>,
    solves: Vec<f64>,
}

fn quantiles(v: &mut [f64]) -> String {
    if v.is_empty() {
        return "—".into();
    }
    v.sort_by(f64::total_cmp);
    let at = |t: f64| v[((v.len() - 1) as f64 * t).round() as usize];
    format!("{:.6} / {:.6} / {:.6}", at(0.0), at(0.5), at(1.0))
}

impl Stats {
    fn print(&mut self, label: &str) {
        println!(
            "| {label} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} |",
            self.runs,
            self.bounded,
            self.too_large,
            quantiles(&mut self.ratio_p),
            quantiles(&mut self.ratio_p0),
            quantiles(&mut self.ratio_mu),
            self.e_cert,
            quantiles(&mut self.ratio_e),
            self.lu_cert,
            quantiles(&mut self.ratio_lu),
        );
    }
}

fn print_header() {
    println!(
        "| family | runs | E″ bounded | E″ residual too large | E″ ε/‖e‖∞ min/med/max | E″ sem correção ε/‖e‖∞ | μ/‖A⁻¹v‖₂ | E certified | E ε/‖e‖∞ min/med/max | E′ certified | E′ ε/‖e‖∞ min/med/max |"
    );
    println!("|---|---:|---:|---:|---|---|---|---:|---|---:|---|");
}

/// One small system: `x̃` in `f64` and polished, the exact errors, E″ (and,
/// when `compare`, E and E′ on the same residual), checked.
fn run_small(
    a: &Dense,
    b: &[f64],
    opts: &ProbabilisticBoundOptions,
    compare: bool,
    st: &mut [Stats; 2],
    what: &str,
) -> Result<(), String> {
    let m = a.csr();
    let lu = DenseLu::new(a);
    let lut = DenseLu::new(&a.transpose());
    let exact = a.exact_solve(b);
    let mut x = b.to_vec();
    lu.solve(&mut x);
    if !x.iter().all(|v| v.is_finite()) {
        return Ok(());
    }
    let mut xd: Vec<Dd> = x.iter().map(|&v| Dd::from_f64(v)).collect();
    let _ = polish(
        &m,
        b,
        &mut xd,
        &mut |s| lu.solve(s),
        &PolishOptions::default(),
    )
    .expect("dimensions");
    let factors = {
        let mut f = Lu::<f64>::new(LuOptions::default());
        f.factorize(&a.csc())
            .ok()
            .and_then(|()| f.triangular_factors())
    };
    // A rigorous lower bound of ‖A⁻¹‖₂: ‖A⁻¹v‖₂/‖v‖₂ in rationals, for `v`
    // from a few steps of the power method on A⁻ᵀA⁻¹ in `f64`.
    let witness = exact.as_ref().and_then(|_| {
        let n = a.n;
        let mut v = vec![1.0; n];
        for _ in 0..30 {
            lu.solve(&mut v);
            lut.solve(&mut v);
            let nv = v.iter().fold(0.0_f64, |m, x| m.max(x.abs()));
            if !(nv.is_finite() && nv > 0.0) {
                return None;
            }
            for x in &mut v {
                *x /= nv;
            }
        }
        let w = a.exact_solve(&v)?;
        let num = w.iter().fold(zero(), |acc, x| acc + x.clone() * x.clone());
        let den = v.iter().fold(zero(), |acc, &x| acc + q(x) * q(x));
        Some((num, den))
    });
    for (v, (r, xs)) in [
        (
            residual(&m, &x, b).expect("dims"),
            x.iter().map(|&v| q(v)).collect::<Vec<_>>(),
        ),
        (
            residual_of_dd(&m, &xd, b).expect("dims"),
            xd.iter().map(|&v| qd(v)).collect(),
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let e: Option<Vec<RBig>> = exact.as_ref().map(|xe| {
            xs.iter()
                .zip(xe)
                .map(|(a, b)| a.clone() - b.clone())
                .collect()
        });
        let pb = forward_error_bound_probabilistic(&m, &r, &mut |s| lu.solve(s), opts)
            .expect("dimensions");
        check(&pb, e.as_deref(), &format!("{what}/{v}"))?;
        let s = &mut st[v];
        s.runs += 1;
        s.solves.push(pb.solves as f64);
        if pb.outcome == ProbabilisticOutcome::ResidualTooLarge {
            s.too_large += 1;
        }
        let err = e.as_deref().map_or(0.0, norm_f64);
        if pb.is_bounded() {
            s.bounded += 1;
            if err > 0.0 {
                s.ratio_p.push(pb.norm_inf / err);
            }
            if let Some(w) = &witness {
                let (num, den) = w;
                // ‖A⁻¹v‖₂² = num/den exactly; a false μ is μ² < that.
                if q(pb.inverse_norm_2) * q(pb.inverse_norm_2) * den.clone() < num.clone() {
                    return Err(format!(
                        "{what}/{v}: FALSE μ = {:e} < ‖A⁻¹v‖₂/‖v‖₂",
                        pb.inverse_norm_2
                    ));
                }
                s.ratio_mu
                    .push(pb.inverse_norm_2 / (num.to_f64().value() / den.to_f64().value()).sqrt());
            }
        }
        // Without the correction the bound is μ‖r‖₂: it exercises μ.
        let mut o0 = *opts;
        o0.first_order_correction = false;
        let pb0 = forward_error_bound_probabilistic(&m, &r, &mut |s| lu.solve(s), &o0)
            .expect("dimensions");
        check(&pb0, e.as_deref(), &format!("{what}/{v}/no correction"))?;
        if pb0.is_bounded() && err > 0.0 {
            s.ratio_p0.push(pb0.norm_inf / err);
        }
        if compare {
            let eb: ForwardErrorBound = forward_error_bound(
                &m,
                &r,
                &mut |c| lut.solve(c),
                &ForwardErrorOptions::default(),
            )
            .expect("dims");
            if eb.is_certified() {
                s.e_cert += 1;
                if err > 0.0 {
                    s.ratio_e.push(eb.norm_inf / err);
                }
            }
            if let Some(f) = &factors {
                let lb = forward_error_bound_lu(&m, &r, f, &FactorBoundOptions::default())
                    .expect("checked");
                if lb.is_certified() {
                    s.lu_cert += 1;
                    if err > 0.0 {
                        s.ratio_lu.push(lb.norm_inf / err);
                    }
                }
            }
        }
    }
    Ok(())
}

/// The small families; returns the stats (`x̃` in `f64`, polished).
fn small_families(
    count: usize,
    seed: u64,
    compare: bool,
) -> Result<Vec<(String, [Stats; 2])>, String> {
    let mut rng = Rng(seed);
    let opts = ProbabilisticBoundOptions::default();
    let mut out = Vec::new();
    for &kappa in &[1e2, 1e6, 1e10, 1e14] {
        let mut st = [Stats::default(), Stats::default()];
        for c in 0..count {
            let n = 2 + c % 7;
            let a = dense_kappa(n, kappa, &mut rng);
            let b = rhs(n, &mut rng);
            run_small(&a, &b, &opts, compare, &mut st, &format!("κ{kappa:e}/{c}"))?;
        }
        out.push((format!("dense κ = {kappa:e}, n 2–8"), st));
    }
    let mut st = [Stats::default(), Stats::default()];
    for c in 0..count {
        let n = 2 + c % 7;
        let a = sparse_random(n, 0.4, 3.0 * rng.unit(), &mut rng);
        let b = rhs(n, &mut rng);
        run_small(&a, &b, &opts, compare, &mut st, &format!("sparse/{c}"))?;
    }
    out.push(("sparse random, n 2–8".into(), st));
    for (name, make) in [
        ("Hilbert", hilbert as fn(usize) -> Dense),
        ("Vandermonde", vandermonde as fn(usize) -> Dense),
    ] {
        for n in [4, 6, 8, 10, 12] {
            let mut st = [Stats::default(), Stats::default()];
            let a = make(n);
            for c in 0..count.min(8) {
                let b = rhs(n, &mut rng);
                run_small(&a, &b, &opts, compare, &mut st, &format!("{name}{n}/{c}"))?;
            }
            out.push((format!("{name} n = {n}"), st));
        }
    }
    Ok(out)
}

// ---------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------

#[test]
fn small_systems_never_get_a_false_bound() {
    small_families(14, 0x00FE_4001, false).unwrap_or_else(|e| panic!("{e}"));
}

#[test]
fn a_well_conditioned_system_is_bounded_tightly() {
    let mut rng = Rng(7);
    let a = dense_kappa(6, 10.0, &mut rng);
    let b = rhs(6, &mut rng);
    let lu = DenseLu::new(&a);
    let mut x = b.clone();
    lu.solve(&mut x);
    let m = a.csr();
    let r = residual(&m, &x, &b).expect("dims");
    let pb = forward_error_bound_probabilistic(
        &m,
        &r,
        &mut |s| lu.solve(s),
        &ProbabilisticBoundOptions::default(),
    )
    .expect("dims");
    let e: Vec<RBig> = a
        .exact_solve(&b)
        .expect("nonsingular")
        .into_iter()
        .zip(&x)
        .map(|(xe, &xv)| q(xv) - xe)
        .collect();
    check(&pb, Some(&e), "tight").unwrap_or_else(|s| panic!("{s}"));
    let err = norm_f64(&e);
    assert!(pb.is_bounded() && pb.solves == 34, "{pb:?}");
    assert!(
        err > 0.0 && pb.norm_inf / err < 1.001,
        "ratio {}",
        pb.norm_inf / err
    );
    // ‖A⁻¹‖₂ = 1 here (singular values 1 to 1/10 of A: ‖A⁻¹‖₂ = 10).
    assert!(
        pb.inverse_norm_2 >= 10.0 && pb.inverse_norm_2 < 1000.0,
        "{pb:?}"
    );
}

/// Solves that are wrong in several ways: never a false bound.
#[test]
fn spoiled_solves_never_give_a_false_bound() {
    let mut rng = Rng(0x5B01);
    let opts = ProbabilisticBoundOptions::default();
    for c in 0..120 {
        let n = 2 + c % 6;
        let a = dense_kappa(n, 10f64.powf(1.0 + 12.0 * rng.unit()), &mut rng);
        let other = dense_kappa(n, 10.0, &mut rng);
        let b = rhs(n, &mut rng);
        let lu = DenseLu::new(&a);
        let lo = DenseLu::new(&other);
        let mut x = b.clone();
        lu.solve(&mut x);
        let m = a.csr();
        let r = residual(&m, &x, &b).expect("dims");
        let e: Vec<RBig> = a
            .exact_solve(&b)
            .expect("nonsingular")
            .into_iter()
            .zip(&x)
            .map(|(xe, &xv)| q(xv) - xe)
            .collect();
        let mut noise = Rng(c as u64 + 1);
        let kind = c % 5;
        let mut solve = |s: &mut [f64]| match kind {
            0 => {
                lu.solve(s);
                for v in s.iter_mut() {
                    *v *= 1.0 + 1e-3 * noise.sym();
                }
            }
            1 => {
                lu.solve(s);
                for v in s.iter_mut() {
                    *v *= 0.5;
                }
            }
            2 => {
                for v in s.iter_mut() {
                    *v = noise.sym();
                }
            }
            3 => lo.solve(s),
            _ => s.fill(0.0),
        };
        let pb = forward_error_bound_probabilistic(&m, &r, &mut solve, &opts).expect("dims");
        check(&pb, Some(&e), &format!("spoiled {kind}/{c}")).unwrap_or_else(|s| panic!("{s}"));
    }
}

#[test]
fn exactly_singular_matrices_are_never_bounded() {
    let mut rng = Rng(0x5106);
    let opts = ProbabilisticBoundOptions::default();
    for c in 0..200 {
        let n = 3 + c % 6;
        let a = integers_singular(n, &mut rng);
        let lu = DenseLu::new(&a);
        let b = rhs(n, &mut rng);
        let m = a.csr();
        let x = vec![0.0; n];
        let r = residual(&m, &x, &b).expect("dims");
        // The LU of a singular matrix (whatever it returns), and a solve of
        // a nonsingular neighbour.
        let mut near = a.clone();
        near.a[0] += 1.0;
        let ln = DenseLu::new(&near);
        for neighbour in [false, true] {
            let pb = forward_error_bound_probabilistic(
                &m,
                &r,
                &mut |s| if neighbour { ln.solve(s) } else { lu.solve(s) },
                &opts,
            )
            .expect("dims");
            check(&pb, None, &format!("singular/{c}/{neighbour}"))
                .unwrap_or_else(|s| panic!("{s}"));
        }
    }
}

/// The probability is real: `A = diag(ε, 1, …, 1)` has `u = e₁`, so the
/// bad event of one sample is `|z₁| < t`, of probability `2t` (Lemma A
/// with (A1) gives `2√2(t + η)`). With `k = 1` and `δ = ½`, the bound of
/// `‖A⁻¹‖₂ = 1/ε` must fail at a frequency near `2t ≈ 0.35`, nonzero and
/// below `δ̂`.
#[test]
fn calibration_the_failure_frequency_is_below_delta_hat_and_not_zero() {
    let n = 5;
    let eps = f64::from_bits((1023 - 20) << 52); // 2⁻²⁰, 1/ε exact
    let mut a = Dense {
        n,
        a: vec![0.0; n * n],
    };
    for i in 0..n {
        a.a[i * n + i] = if i == 0 { eps } else { 1.0 };
    }
    let m = a.csr();
    let lu = DenseLu::new(&a);
    let r = vec![Interval::ZERO; n];
    let mut opts = ProbabilisticBoundOptions::default();
    opts.samples = 1;
    opts.failure_probability = 0.5;
    opts.refine = false;
    let runs = 4000;
    let (mut false_mu, mut delta_hat, mut t) = (0, 0.0, 0.0);
    for seed in 0..runs {
        opts.seed = seed;
        let pb =
            forward_error_bound_probabilistic(&m, &r, &mut |s| lu.solve(s), &opts).expect("dims");
        assert!(pb.is_bounded(), "{pb:?}");
        (delta_hat, t) = (pb.failure_probability, pb.threshold);
        if pb.inverse_norm_2 < 1.0 / eps {
            false_mu += 1;
        }
    }
    let freq = f64::from(false_mu) / runs as f64;
    println!(
        "t = {t}, δ̂ = {delta_hat}, frequency of a false μ = {freq} (2t = {})",
        2.0 * t
    );
    assert!(delta_hat <= 0.5 && delta_hat > 0.49);
    // 4000 draws of a Bernoulli(2t ≈ 0.354): standard deviation ≈ 0.0076.
    assert!(
        (freq - 2.0 * t).abs() < 0.04,
        "frequency {freq}, 2t = {}",
        2.0 * t
    );
    assert!(freq > 0.0 && freq < delta_hat);
}

/// The same calibration with an adversarial solve that spends the residual
/// budget: it returns `A⁻¹(z − s)` with `s = ±min(|z₁|, 0.95 t) e₁`, so that
/// `‖s‖₂` is close to `t` and `|y₁|` is as small as the residual allows.
/// The bound must still fail at a frequency below `δ̂` (Lemma W does not
/// care how `y` was obtained); a version that forgot `ν` in `t − ν` would
/// fail with `|z₁| < 1.95 t`, about `0.69 > δ̂`.
#[test]
fn calibration_with_a_solve_that_spends_the_residual_budget() {
    let n = 5;
    let eps = f64::from_bits((1023 - 20) << 52);
    let mut a = Dense {
        n,
        a: vec![0.0; n * n],
    };
    for i in 0..n {
        a.a[i * n + i] = if i == 0 { eps } else { 1.0 };
    }
    let m = a.csr();
    let r = vec![Interval::ZERO; n];
    let mut opts = ProbabilisticBoundOptions::default();
    opts.samples = 1;
    opts.failure_probability = 0.5;
    opts.refine = false;
    opts.first_order_correction = false;
    let runs = 4000;
    let (mut false_mu, mut delta_hat, mut t) = (0, 0.0, 0.0);
    for seed in 0..runs {
        opts.seed = seed;
        // `t` of the previous run is that of this one (it depends on `n`
        // and the options only); the first run uses a safe guess.
        let budget = if t > 0.0 { 0.95 * t } else { 0.1 };
        let mut solve = |z: &mut [f64]| {
            let s1 = z[0].signum() * z[0].abs().min(budget);
            z[0] = (z[0] - s1) / eps;
        };
        let pb = forward_error_bound_probabilistic(&m, &r, &mut solve, &opts).expect("dims");
        assert!(pb.is_bounded(), "{pb:?}");
        (delta_hat, t) = (pb.failure_probability, pb.threshold);
        if pb.inverse_norm_2 < 1.0 / eps {
            false_mu += 1;
        }
    }
    let freq = f64::from(false_mu) / runs as f64;
    println!("adversarial: δ̂ = {delta_hat}, frequency of a false μ = {freq}");
    assert!(
        freq > 0.0 && freq < delta_hat,
        "frequency {freq}, δ̂ = {delta_hat}"
    );
}

/// With a large `δ`, `μ` is close to `‖A⁻¹‖₂` and the norms that enter
/// the bound must be 2-norms: `A = I` of order 64, `r = 𝟙`, so `e = 𝟙`
/// and `‖e‖₂ = 8` exactly. `μ ≈ ‖z‖₂/t ≈ 7` here, so a bound that used
/// `‖r‖∞` (or `‖r − A d‖∞`) would be false; the correction is
/// deliberately poor (the second solve returns half the answer).
#[test]
fn the_norms_of_the_residuals_are_two_norms() {
    let n = 64;
    let mut a = Dense {
        n,
        a: vec![0.0; n * n],
    };
    for i in 0..n {
        a.a[i * n + i] = 1.0;
    }
    let m = a.csr();
    let r = vec![Interval::point(1.0); n];
    let mut opts = ProbabilisticBoundOptions::default();
    opts.samples = 1;
    opts.failure_probability = 0.9;
    opts.refine = false;
    for correct in [false, true] {
        opts.first_order_correction = correct;
        let mut calls = 0;
        let mut solve = |z: &mut [f64]| {
            calls += 1;
            if calls == 2 {
                for v in z.iter_mut() {
                    *v *= 0.5;
                }
            }
        };
        let pb = forward_error_bound_probabilistic(&m, &r, &mut solve, &opts).expect("dims");
        assert!(pb.is_bounded(), "{pb:?}");
        assert!(pb.inverse_norm_2 < 8.0, "the test needs μ < 8: {pb:?}");
        assert!(
            pb.norm_2 >= 8.0 && pb.norm_inf >= 1.0,
            "correction {correct}: {pb:?}"
        );
        assert!(pb.componentwise.iter().all(|&c| c >= 1.0));
    }
}

/// Regression (review FE4R, C1): `‖A⁻¹‖₂` near `2¹⁰²⁴ t` makes the quotient
/// `μ_i` overflow; it used to reach `Interval::point(+∞)`, a panic in every
/// build. Now *not finite*.
#[test]
fn an_overflowing_inverse_norm_is_not_finite_not_a_panic() {
    for a in [
        Dense {
            n: 1,
            a: vec![1e-308],
        },
        Dense {
            n: 1,
            a: vec![f64::MIN_POSITIVE],
        },
        Dense {
            n: 2,
            a: vec![4e-308, 0.0, 0.0, 1.0],
        },
    ] {
        let m = a.csr();
        let lu = DenseLu::new(&a);
        let r = vec![Interval::point(1.0); a.n];
        for refine in [false, true] {
            let mut o = ProbabilisticBoundOptions::default();
            o.refine = refine;
            let pb =
                forward_error_bound_probabilistic(&m, &r, &mut |s| lu.solve(s), &o).expect("dims");
            assert_eq!(pb.outcome, ProbabilisticOutcome::NotFinite, "{a:?}: {pb:?}");
            check(&pb, None, "overflow").unwrap_or_else(|s| panic!("{s}"));
        }
    }
}

/// Calibration in the extreme direction of Ball's theorem (review FE4R,
/// C8): `A = [[(1+σ)/2, (1−σ)/2], [(1−σ)/2, (1+σ)/2]]`, `σ = 2⁻²⁰`, has
/// `u = (1, −1)/√2`, where the density of `uᵀc` is `√2` at `0` — the
/// constant of (A1) is attained. With `k = 1`, `δ = 0.3`, a false `μ` has
/// probability `P(|uᵀz| < t) ≈ 2√2 t − 2t² ≈ 0.2775`, just below `δ̂`. A
/// constant `2` in place of `2√2` would give `t = 0.15` and `≈ 0.379 > δ̂`:
/// caught here, but not by the calibration with `u = e₁` (density 1).
#[test]
fn calibration_in_the_extreme_direction_of_ball() {
    let sigma = f64::from_bits((1023 - 20) << 52);
    let (p, q) = (0.5 + 0.5 * sigma, 0.5 - 0.5 * sigma); // exact: σ = 2⁻²⁰
    let a = Dense {
        n: 2,
        a: vec![p, q, q, p],
    };
    let m = a.csr();
    let lu = DenseLu::new(&a);
    let r = vec![Interval::ZERO; 2];
    let mut opts = ProbabilisticBoundOptions::default();
    opts.samples = 1;
    opts.failure_probability = 0.3;
    opts.refine = false;
    let runs = 8000;
    let (mut false_mu, mut delta_hat, mut t) = (0, 0.0, 0.0);
    for seed in 0..runs {
        opts.seed = seed;
        let pb =
            forward_error_bound_probabilistic(&m, &r, &mut |s| lu.solve(s), &opts).expect("dims");
        assert!(pb.is_bounded(), "{pb:?}");
        (delta_hat, t) = (pb.failure_probability, pb.threshold);
        // ‖A⁻¹‖₂ = 1/σ exactly (eigenvalues 1 and σ).
        if pb.inverse_norm_2 < 1.0 / sigma {
            false_mu += 1;
        }
    }
    let freq = f64::from(false_mu) / runs as f64;
    let expected = 2.0 * core::f64::consts::SQRT_2 * t - 2.0 * t * t;
    println!("Ball direction: t = {t}, δ̂ = {delta_hat}, frequency {freq}, expected {expected}");
    // 8000 Bernoulli(0.2775): standard deviation ≈ 0.005.
    assert!(
        (freq - expected).abs() < 0.02,
        "frequency {freq}, expected {expected}"
    );
    assert!(freq < delta_hat, "frequency {freq} ≥ δ̂ = {delta_hat}");
}

#[test]
fn the_empty_system_is_bounded() {
    let a = CsrMatrix::from_raw_parts(0, vec![0], vec![], vec![]).expect("empty");
    let pb = forward_error_bound_probabilistic(
        &a,
        &[],
        &mut |_| panic!("no solve"),
        &ProbabilisticBoundOptions::default(),
    )
    .expect("dims");
    assert!(pb.is_bounded() && pb.norm_inf == 0.0 && pb.solves == 0);
}

#[test]
fn dimensions_options_and_non_finite_data() {
    use ProbabilisticOutcome::{Bounded, InvalidOptions, NotFinite};
    let a = hilbert(3);
    let m = a.csr();
    let lu = DenseLu::new(&a);
    let r = residual(&m, &[1.0; 3], &[1.0; 3]).expect("dims");
    let run = |r: &[Interval], opts: &ProbabilisticBoundOptions, bad: bool| {
        forward_error_bound_probabilistic(
            &m,
            r,
            &mut |s| {
                lu.solve(s);
                if bad {
                    s[0] = f64::NAN;
                }
            },
            opts,
        )
    };
    let def = ProbabilisticBoundOptions::default();
    assert!(matches!(
        run(&r[..2], &def, false),
        Err(VerifyError::Dimension {
            expected: 3,
            got: 2
        })
    ));
    let rect = CsrMatrix::from_raw_parts(3, vec![0, 1, 1, 1], vec![0], vec![1.0]).expect("ok");
    let rect = CsrMatrix { n_cols: 2, ..rect };
    assert!(
        forward_error_bound_probabilistic(&rect, &r, &mut |_| {}, &def).is_err(),
        "not square"
    );
    let outcome = |r: &[Interval], o: &ProbabilisticBoundOptions, bad: bool| {
        let b = run(r, o, bad).expect("dims");
        assert!(!b.is_bounded() || b.norm_inf.is_finite());
        b.outcome
    };
    // `δ < 2⁻⁶⁴` is refused: the seed has 64 bits (review FE4R, C5).
    let below = f64::from_bits((1023 - 65) << 52);
    for (k, d) in [
        (0, 0.5),
        (4, 0.0),
        (4, 1.0),
        (4, f64::NAN),
        (4, -1.0),
        (64, below),
    ] {
        let mut o = def;
        o.samples = k;
        o.failure_probability = d;
        assert_eq!(outcome(&r, &o, false), InvalidOptions, "k = {k}, δ = {d}");
    }
    let mut o = def;
    o.failure_probability = f64::from_bits((1023 - 64) << 52);
    assert_eq!(outcome(&r, &o, false), Bounded, "δ = 2⁻⁶⁴ is allowed");
    let mut o = def;
    o.anti_concentration = AntiConcentration::PaleyZygmund;
    assert_eq!(
        outcome(&r, &o, false),
        InvalidOptions,
        "(A2) with 16 samples"
    );
    o.samples = 80;
    assert_eq!(outcome(&r, &o, false), Bounded, "(A2) with 80 samples");
    assert_eq!(outcome(&r, &def, true), NotFinite, "a NaN from the solve");
    let mut empty = r.clone();
    empty[1] = Interval::EMPTY;
    assert_eq!(outcome(&empty, &def, false), NotFinite);
    let mut unbounded = r.clone();
    unbounded[1] = Interval::ENTIRE;
    assert_eq!(outcome(&unbounded, &def, false), NotFinite);
}

#[test]
fn counts_of_solves_and_determinism() {
    let mut rng = Rng(11);
    let a = dense_kappa(5, 1e4, &mut rng);
    let m = a.csr();
    let lu = DenseLu::new(&a);
    let b = rhs(5, &mut rng);
    let mut x = b.clone();
    lu.solve(&mut x);
    let r = residual(&m, &x, &b).expect("dims");
    let run = |o: &ProbabilisticBoundOptions| {
        forward_error_bound_probabilistic(&m, &r, &mut |s| lu.solve(s), o).expect("dims")
    };
    let def = ProbabilisticBoundOptions::default();
    let first = run(&def);
    assert_eq!(first, run(&def), "E4″: the same bits");
    assert_eq!(first.solves, 2 * def.samples + 2);
    let mut o = def;
    o.refine = false;
    assert_eq!(run(&o).solves, def.samples + 1);
    o.first_order_correction = false;
    assert_eq!(run(&o).solves, def.samples);
    let mut o = def;
    o.seed ^= 1;
    let other = run(&o);
    assert!(other.is_bounded() && other.inverse_norm_2 != first.inverse_norm_2);
}

#[test]
#[should_panic(expected = "violates the invariants")]
fn a_column_repeated_in_a_row_is_refused() {
    let a = CsrMatrix {
        n_cols: 2,
        row_ptr: vec![0, 2, 3],
        col_idx: vec![0, 0, 1],
        val: vec![1.0, 1.0, 1.0],
    };
    let r = vec![Interval::ZERO; 2];
    let _ = forward_error_bound_probabilistic(
        &a,
        &r,
        &mut |_| {},
        &ProbabilisticBoundOptions::default(),
    );
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    /// Theorem E″: never below the exact error (`x̃` in `f64` and polished),
    /// for random dense matrices with entries of mixed magnitudes.
    #[test]
    fn the_bound_never_lies_below_the_true_error(
        n in 1_usize..7,
        seed in any::<u64>(),
        spread in 0.0_f64..4.0,
        bseed in any::<u64>(),
    ) {
        let mut rng = Rng(seed | 1);
        let a = sparse_random(n, 0.7, spread, &mut rng);
        let mut rb = Rng(bseed | 1);
        let b = rhs(n, &mut rb);
        let mut opts = ProbabilisticBoundOptions::default();
        opts.seed = seed.rotate_left(17);
        let mut st = [Stats::default(), Stats::default()];
        let res = run_small(&a, &b, &opts, false, &mut st, "proptest");
        prop_assert!(res.is_ok(), "{}", res.unwrap_err());
    }
}

// ---------------------------------------------------------------------
// Campaigns (ignored): the tables of the report
// ---------------------------------------------------------------------

#[test]
#[ignore = "campaign: prints the table of the report (cargo test --release -- --ignored)"]
fn campaign_small() {
    let count: usize = std::env::var("FE4_COUNT")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(200);
    let fams = small_families(count, 0x00FE_4002, true).unwrap_or_else(|e| panic!("{e}"));
    for (v, label) in [(0, "x̃ in f64"), (1, "x̃ polished")] {
        println!("\n### {label}\n");
        print_header();
        let mut fams = fams.iter().map(|(n, s)| (n.clone(), s)).collect::<Vec<_>>();
        for (name, st) in &mut fams {
            let st: &[Stats; 2] = st;
            // `Stats::print` sorts: on a copy of the vectors.
            let s = &st[v];
            let mut c = Stats {
                runs: s.runs,
                bounded: s.bounded,
                too_large: s.too_large,
                ratio_p: s.ratio_p.clone(),
                ratio_p0: s.ratio_p0.clone(),
                ratio_mu: s.ratio_mu.clone(),
                e_cert: s.e_cert,
                ratio_e: s.ratio_e.clone(),
                lu_cert: s.lu_cert,
                ratio_lu: s.ratio_lu.clone(),
                solves: s.solves.clone(),
            };
            c.print(name);
        }
    }
}

/// A sparse random system of order `n` (about `d` entries per row, a full
/// diagonal; within `band` of it, cyclically, when `band > 0`), the LU of
/// `xingo-sparse`, `x̃ = FTRAN(b)`.
struct Large {
    m: CsrMatrix<f64>,
    lu: Lu<f64>,
    b: Vec<f64>,
    x: Vec<f64>,
}

fn large(n: usize, d: f64, band: usize, rng: &mut Rng) -> Option<Large> {
    let mut ptr = vec![0];
    let (mut idx, mut val) = (Vec::new(), Vec::new());
    for i in 0..n {
        let mut cols: Vec<u32> = vec![u32::try_from(i).expect("small")];
        let extra = (d * 2.0 * rng.unit()).round() as usize;
        for _ in 0..extra {
            // `band = 0`: anywhere; otherwise within `band` of the diagonal
            // (low fill, so that large orders factorize).
            let j = if band == 0 {
                rng.next() % n as u64
            } else {
                let off = rng.next() % (2 * band as u64 + 1);
                (i as u64 + n as u64 + off - band as u64) % n as u64
            };
            cols.push(u32::try_from(j).expect("small"));
        }
        cols.sort_unstable();
        cols.dedup();
        for c in cols {
            idx.push(c);
            val.push(if c as usize == i {
                4.0 * rng.sym() + 0.5
            } else {
                rng.spread(1.0)
            });
        }
        ptr.push(idx.len());
    }
    let m = CsrMatrix::from_raw_parts(n, ptr, idx, val).ok()?;
    let mut lu = Lu::<f64>::new(LuOptions::default());
    lu.factorize(&m.to_csc()).ok()?;
    let b = rhs(n, rng);
    let mut v = SparseVec::from_dense(&b);
    lu.ftran(&mut v);
    let x = v.values().to_vec();
    x.iter()
        .all(|v| v.is_finite())
        .then_some(Large { m, lu, b, x })
}

#[test]
#[ignore = "campaign: prints the growth in n (cargo test --release -- --ignored)"]
fn campaign_scaling() {
    let sizes: Vec<usize> = std::env::var("FE4_SIZES").ok().map_or_else(
        || vec![100, 300, 1000, 3000, 10_000],
        |v| v.split(',').map(|s| s.parse().expect("a size")).collect(),
    );
    let e_max: usize = std::env::var("FE4_E_MAX")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(3000);
    let band: usize = std::env::var("FE4_BAND")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(0);
    let mut rng = Rng(0x00FE_4003);
    println!(
        "| n | nnz(A) | nnz(L+U) | E″ outcome | E″ solves | E″ s | μ | ε_E″ | ε_E″/‖x̃ − x̂‖∞ | ε_E″ sem correção / ‖x̃ − x̂‖∞ | E′ | E solves | E s | ε_E/‖x̃ − x̂‖∞ |"
    );
    println!("|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|");
    for &n in &sizes {
        let Some(mut s) = large(n, 3.0, band, &mut rng) else {
            println!("| {n} | LU failed |");
            continue;
        };
        let f = s.lu.triangular_factors().expect("fresh");
        let nnz_lu = f.l.nnz() + f.u.nnz();
        let r = residual(&s.m, &s.x, &s.b).expect("dims");
        let lu = &mut s.lu;
        let mut solve = |c: &mut [f64]| {
            let mut v = SparseVec::from_dense(c);
            lu.ftran(&mut v);
            c.copy_from_slice(v.values());
        };
        let t0 = Instant::now();
        let pb = forward_error_bound_probabilistic(
            &s.m,
            &r,
            &mut solve,
            &ProbabilisticBoundOptions::default(),
        )
        .expect("dims");
        let tp = t0.elapsed().as_secs_f64();
        let mut nc = ProbabilisticBoundOptions::default();
        nc.first_order_correction = false;
        let pb0 = forward_error_bound_probabilistic(&s.m, &r, &mut solve, &nc).expect("dims");
        // x̂: polished; the reference error ‖x̃ − x̂‖∞ is measured, not proved
        // (x̂'s own error is bounded by E″ on its residual, printed below).
        let mut xd: Vec<Dd> = s.x.iter().map(|&v| Dd::from_f64(v)).collect();
        let _ = polish(&s.m, &s.b, &mut xd, &mut solve, &PolishOptions::default()).expect("dims");
        let rd = residual_of_dd(&s.m, &xd, &s.b).expect("dims");
        let pref = forward_error_bound_probabilistic(
            &s.m,
            &rd,
            &mut solve,
            &ProbabilisticBoundOptions::default(),
        )
        .expect("dims");
        let diff =
            s.x.iter()
                .zip(&xd)
                .map(|(&a, &b)| (qd(Dd::from_f64(a)) - qd(b)).to_f64().value().abs())
                .fold(0.0, f64::max);
        let lub =
            forward_error_bound_lu(&s.m, &r, &f, &FactorBoundOptions::default()).expect("checked");
        let (e_solves, te, e_ratio) = if n <= e_max {
            let lu = &mut s.lu;
            let mut solve_t = |c: &mut [f64]| {
                let mut v = SparseVec::from_dense(c);
                lu.btran(&mut v);
                c.copy_from_slice(v.values());
            };
            let t1 = Instant::now();
            let eb = forward_error_bound(&s.m, &r, &mut solve_t, &ForwardErrorOptions::default())
                .expect("dims");
            (
                eb.solves.to_string(),
                format!("{:.3}", t1.elapsed().as_secs_f64()),
                format!("{:.6}", eb.norm_inf / diff),
            )
        } else {
            ("—".into(), "—".into(), "—".into())
        };
        println!(
            "| {n} | {} | {nnz_lu} | {:?} | {} | {tp:.3} | {:.3e} | {:.3e} | {:.6} | {:.3e} | {:?} | {e_solves} | {te} | {e_ratio} |",
            s.m.nnz(),
            pb.outcome,
            pb.solves,
            pb.inverse_norm_2,
            pb.norm_inf,
            pb.norm_inf / diff,
            pb0.norm_inf / diff,
            lub.outcome,
        );
        println!(
            "|   | x̂: E″ bound {:.3e} ({:?}); ‖x̃ − x̂‖∞ = {diff:.3e} |",
            pref.norm_inf, pref.outcome
        );
    }
}
