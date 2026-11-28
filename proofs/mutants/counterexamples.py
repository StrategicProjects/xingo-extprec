"""Concrete counterexamples to the mutated statements of check.sh.

A mutant rejected by the tools shows that the proof is sensitive to the
change; a counterexample shows, in addition, that the mutated statement is
false. Each case below runs the mutated algorithm in binary64 (Python floats
are binary64 with round-to-nearest-even; math.fma is a correctly rounded
FMA, Python >= 3.13) and compares with exact rationals. It also checks that
the original algorithm satisfies the proved statement on the same input.

Run: python3 -I proofs/mutants/counterexamples.py   (exit status 0 = all
mutated statements refuted, all originals satisfied).
"""
import math
import sys
from fractions import Fraction as Q

U = Q(2) ** -53
ETA = Q(2) ** -1074
failures = 0


def report(name, ok, detail):
    global failures
    print(f"  {'ok  ' if ok else 'FAIL'}  {name}: {detail}")
    if not ok:
        failures += 1


# --- Algorithm M3 (dd squared), src/dd.rs -----------------------------------
def m3(xh, xl, two=2.0):
    ch = xh * xh
    cl1 = math.fma(xh, xh, -ch)
    c = math.fma(two * xh, xl, cl1)
    zh = ch + c
    z = zh - ch
    return zh, c - z


def m3_relerr(xh, xl, two=2.0):
    zh, zl = m3(xh, xl, two)
    x = Q(xh) + Q(xl)
    return abs(Q(zh) + Q(zl) - x * x) / (x * x) / (U * U)


xh = float.fromhex("0x1.00ba07a649e0ep+0")
xl = float.fromhex("-0x1.fd95502f7b724p-54")
assert xh + xl == xh  # a normalized double-double
r = m3_relerr(xh, xl)
report("M3 original", r <= 3, f"relative error {float(r):.4f} u^2 <= 3 u^2")
report("m3-bound-2.5u2", r > Q(5, 2), f"same input: {float(r):.4f} u^2 > 2.5 u^2")
r = m3_relerr(xh, xl, two=1.0)
report("m3-no-factor-2", r > 3, f"same input: {float(r):.3e} u^2 > 3 u^2")


# --- Algorithm M1 (dd times f64), src/dd.rs ----------------------------------
def m1(xh, xl, y, keep_cl1=True):
    ch = xh * y
    cl1 = math.fma(xh, y, -ch)
    c = math.fma(xl, y, cl1 if keep_cl1 else 0.0)
    zh = ch + c
    z = zh - ch
    return zh, c - z


def m1_relerr(xh, xl, y, keep_cl1=True):
    zh, zl = m1(xh, xl, y, keep_cl1)
    p = (Q(xh) + Q(xl)) * Q(y)
    return abs(Q(zh) + Q(zl) - p) / abs(p) / (U * U)


xh = float.fromhex("0x1.25e7ad9085ab2p+0")
xl = float.fromhex("-0x1.ed2e01a3c6a1ep-54")
y = float.fromhex("0x1.13e0fe19e6ba3p+0")
assert xh + xl == xh
r = m1_relerr(xh, xl, y)
report("M1 original", r <= 2, f"relative error {float(r):.4f} u^2 <= 2 u^2")
report("m1-bound-1.5u2", r > Q(3, 2), f"same input: {float(r):.4f} u^2 > 1.5 u^2")
r = m1_relerr(xh, xl, y, keep_cl1=False)
report("m1-no-cl1", r > 2, f"same input: {float(r):.3e} u^2")


# --- Algorithm D1 (dd divided by f64), src/dd.rs ------------------------------
def d1(xh, xl, y, keep_xl=True):
    th = xh / y
    pih = th * y
    pil = math.fma(th, y, -pih)
    dh = xh - pih
    dt = dh - pil
    d = dt + xl if keep_xl else dt
    tl = d / y
    zh = th + tl
    z = zh - th
    return zh, tl - z


def d1_relerr(xh, xl, y, keep_xl=True):
    zh, zl = d1(xh, xl, y, keep_xl)
    q = (Q(xh) + Q(xl)) / Q(y)
    return abs(Q(zh) + Q(zl) - q) / abs(q) / (U * U)


xh = float.fromhex("0x1.2760cac66f2a8p+0")
xl = float.fromhex("-0x1.e2ac19921588ep-54")
y = float.fromhex("0x1.214436e6134dcp+0")
assert xh + xl == xh
r = d1_relerr(xh, xl, y)
report("D1 original", r <= 3, f"relative error {float(r):.4f} u^2 <= 3 u^2")
report("d1-bound-2.5u2", r > Q(5, 2), f"same input: {float(r):.4f} u^2 > 2.5 u^2")
r = d1_relerr(xh, xl, y, keep_xl=False)
report("d1-no-xl", r > 3, f"same input: {float(r):.3e} u^2")


# --- Algorithm R (square root of a dd), src/dd.rs -----------------------------
def r_alg(xh, xl, keep_xl=True):
    sh = math.sqrt(xh)
    r1 = math.fma(-sh, sh, xh)
    r2 = xl + r1 if keep_xl else r1
    sl = r2 / (2.0 * sh)
    zh = sh + sl
    z = zh - sh
    return zh, sl - z


def r_exceeds(xh, xl, c, keep_xl=True):
    """|z - sqrt(x)| > c sqrt(x), decided exactly by comparing squares."""
    zh, zl = r_alg(xh, xl, keep_xl)
    z, x = Q(zh) + Q(zl), Q(xh) + Q(xl)
    return z * z > (1 + c) ** 2 * x or z * z < (1 - c) ** 2 * x


xh = float.fromhex("0x1.00008ec124366p+0")
xl = float.fromhex("-0x1.ff7b3c9a15502p-54")
assert xh + xl == xh
report("R original", not r_exceeds(xh, xl, Q(25, 8) * U * U), "error <= 25/8 u^2 (about 3.11 u^2)")
report("r-bound-3u2", r_exceeds(xh, xl, 3 * U * U), "same input: error > 3 u^2")
report("r-no-xl", r_exceeds(xh, xl, Q(25, 8) * U * U, keep_xl=False), "same input: error > 25/8 u^2")


# --- Lemma S (a tiny addend to a dd, Algorithm A1), Chapter 11.11 ------------
def two_sum(a, b):
    s = a + b
    a1 = s - b
    b1 = s - a1
    return s, (a - a1) + (b - b1)


def a1_alg(ah, al, b, keep_al=True):
    sh, sl = two_sum(ah, b)
    v = al + sl if keep_al else sl
    zh = sh + v
    z = zh - sh
    return zh, v - z


def s_err(ah, al, b, keep_al=True):
    zh, zl = a1_alg(ah, al, b, keep_al)
    return abs(Q(zh) + Q(zl) - (Q(ah) + Q(al) + Q(b))) / (U * U * abs(Q(ah)))


ah = float.fromhex("0x1.00f6676eae347p+0")
al = float.fromhex("-0x1.ffde45153c55ap-54")
b = float.fromhex("-0x1.1f6b10e9e2c0ep-64")
assert ah + al == ah and abs(Q(b)) <= Q(2) ** -63 * abs(Q(ah))
r = s_err(ah, al, b)
report("Lemma S original", r <= 1 + Q(2) ** -9, f"error {float(r):.4f} u^2 |a_h| <= (1 + 2^-9) u^2 |a_h|")
report("s-bound-half", r > Q(1, 2), f"same input: {float(r):.4f} u^2 |a_h| > u^2 |a_h| / 2")
r = s_err(ah, al, b, keep_al=False)
report("s-no-al", r > 1 + Q(2) ** -9, f"same input: {float(r):.3e} u^2 |a_h|")


# --- Lemma L6 (e ln 2), Chapter 11.11 -----------------------------------------
# Not exact rationals: ln 2 is evaluated with 120 decimal digits (the bound
# |A + B + C - ln 2| <= 2^-157 itself is proved in rocq/L6.v by Coq Interval;
# the check below only confirms it and refutes the mutant ln2-158).
from decimal import Decimal, getcontext

getcontext().prec = 120
LN2 = Decimal(2).ln()
LA = float.fromhex("0x1.62e42fefa3800p-1")
LB = float.fromhex("0x1.ef35793c76730p-45")
LC = float.fromhex("0x1.f97b57a079a19p-103")


def dec(q):
    return Decimal(q.numerator) / Decimal(q.denominator)


def l6(e, keep_q=True):
    e = float(e)
    a = e * LA
    p = e * LB
    q = math.fma(e, LB, -p)
    s = a + p
    t = p - (s - a)
    ec = e * LC
    w = q + ec if keep_q else ec
    v = t + w
    return dec(Q(s) + Q(v))


def l6_err(e, keep_q=True):
    return abs(l6(e, keep_q) - Decimal(e) * LN2) / abs(Decimal(e) * LN2) / dec(U * U)


d = abs(dec(Q(LA) + Q(LB) + Q(LC)) - LN2)
report("L6 ln 2 split (numerical)", d <= dec(Q(2) ** -157), f"|A + B + C - ln 2| = {float(d):.3e} <= 2^-157")
report("ln2-158 (numerical)", d > dec(Q(2) ** -158), "the gap exceeds 2^-158")
r = l6_err(1523)
report("L6 original (numerical)", r <= 1 + dec(Q(2) ** -40), f"e = 1523: error {float(r):.4f} u^2 |e ln 2|")
report("l6-bound-quarter (numerical)", r > Decimal(1) / 4, "same e: error > u^2 |e ln 2| / 4")
r = l6_err(544, keep_q=False)
report("l6-no-q (numerical)", r > 1 + dec(Q(2) ** -40), f"e = 544: error {float(r):.1f} u^2 |e ln 2|")


# --- Truncated series of Chapter 11.11, rocq/Taylor.v -------------------------
# Not exact rationals: exp, ln, sin and atan are evaluated with 120 decimal
# digits (Decimal.exp and Decimal.ln are correctly rounded; sin and atan by
# their series to 80 terms, far beyond 10^-120 at these arguments). The
# polynomials are exact rationals, in the chapter's form r + r^2 Q(r) or
# r - r^3 Q(r^2). Each case gives the largest ratio over a fine grid of the
# interval (the extremum is at an end point) and compares with the constant.
def series_exp(r, n):  # r + r^2 sum_{m=2}^{n} r^(m-2)/m!
    return r + r * r * sum(r ** (m - 2) / Q(math.factorial(m)) for m in range(2, n + 1))


def series_ln(z, n):  # z - z^2 sum_{m=2}^{n} (-z)^(m-2)/m
    return z - z * z * sum((-z) ** (m - 2) / Q(m) for m in range(2, n + 1))


def series_sin(r, n):  # r - r^3 sum_{m=1}^{n} (-r^2)^(m-1)/(2m+1)!
    return r - r ** 3 * sum((-r * r) ** (m - 1) / Q(math.factorial(2 * m + 1)) for m in range(1, n + 1))


def series_atan(a, n):  # a - a^3 sum_{m=1}^{n} (-a^2)^(m-1)/(2m+1)
    return a - a ** 3 * sum((-a * a) ** (m - 1) / Q(2 * m + 1) for m in range(1, n + 1))


def dsin(x):
    return sum((-1) ** k * x ** (2 * k + 1) / math.factorial(2 * k + 1) for k in range(80))


def datan(x):
    return sum((-1) ** k * x ** (2 * k + 1) / (2 * k + 1) for k in range(80))


def ratio(kind, x, n):
    """|f(x) - P(x)| / |P(x)| (exp, ln) or / |f(x)| (sin, atan), Decimal."""
    if kind == "exp":
        p = dec(series_exp(x, n)); return abs(dec(x).exp() - 1 - p) / abs(p)
    if kind == "ln":
        p = dec(series_ln(x, n)); return abs((1 + dec(x)).ln() - p) / abs(p)
    f = (dsin if kind == "sin" else datan)(dec(x))
    p = dec((series_sin if kind == "sin" else series_atan)(x, n))
    return abs(f - p) / abs(f)


def worst(kind, rho, n):
    pts = [rho * Q(k, 64) for k in range(-64, 65) if k != 0]
    return max((ratio(kind, x, n), x) for x in pts)


B = lambda e: dec(Q(2) ** e)
cases = [  # (name, kind, rho, terms, proved constant, mutated terms, mutated constant)
    ("exp", "exp", Q(543, 100000), 11, B(-111), 10, B(-112)),
    ("expm1", "exp", Q(1, 64), 13, B(-114), 12, B(-114) * 3 / 4),
    ("ln", "ln", Q(218, 10000), 20, B(-114), 19, B(-115)),
    ("sin", "sin", Q(7854, 10000), 14, B(-122), 13, B(-123)),
    ("sinhalf", "sin", Q(3927, 10000), 11, B(-106) / 1000, 10, B(-106) * 9 / 10000),
    ("atan", "atan", Q(1, 64), 9, B(-120), 8, B(-125)),
]
for name, kind, rho, n, k, n1, k1 in cases:
    w, x = worst(kind, rho, n)
    report(f"{name} original (numerical)", w <= k, f"max ratio {float(w / B(-106)):.3e} u^2 <= {float(k / B(-106)):.3e} u^2")
    report(f"{name}-bound (numerical)", w > k1, f"at x = {float(x)}: {float(w / B(-106)):.3e} u^2 > {float(k1 / B(-106)):.3e} u^2")
    w1, x1 = worst(kind, rho, n1)
    report(f"{name}-terms-{n1} (numerical)", w1 > k, f"at x = {float(x1)}: {float(w1 / B(-106)):.3e} u^2 > the constant")
# The intermediate step of Theorem L as written, |tail| <= zeta^20/21 |z|,
# fails for z < 0 (all the terms of the tail have the same sign there).
z = -Q(218, 10000)
tail = abs((1 + dec(z)).ln() - dec(series_ln(z, 20)))
lit = dec(Q(218, 10000) ** 20 / 21 * abs(z))
report("ln-tail-1 (numerical)", tail > lit, f"z = -0.0218: |tail| / (zeta^20/21 |z|) = {float(tail / lit):.4f} > 1")
report("ln tail with 1/(1 - zeta) (numerical)", tail <= lit / (1 - dec(Q(218, 10000))), "|tail| <= zeta^20/21 |z| / (1 - zeta)")


# --- Tables of Chapter 11.11, rocq/Tables.v ----------------------------------
# Numerical (120 digits); the entries are read from src/elementary/tables.rs.
import re
import struct
from pathlib import Path

TABLES = (Path(__file__).resolve().parents[2] / "src" / "elementary" / "tables.rs").read_text(encoding="utf-8")


def table(name):
    body = re.search(rf"const {name}: [^=]+= \[(.*?)\];", TABLES, re.S).group(1)
    body = re.sub(r"//[^\n]*", "", body)
    nums = [int(h.replace("_", ""), 0) for h in re.findall(r"0x[0-9a-fA-F_]+|\b\d+\b", body)]
    return list(zip(nums[::2], nums[1::2]))


def bits(b):
    return Q(*struct.unpack("<d", struct.pack("<Q", b))[0].as_integer_ratio())


def table_ratio(hi, lo, c):
    return abs(dec(bits(hi) + bits(lo)) / c - 1) / dec(U * U)


hi, lo = table("LN_C")[29]
r = table_ratio(hi, lo, (1 + Decimal(11) / 64).ln())
report("tables original LN_C[29] (numerical)", r <= 1 + dec(U), f"ln(1 + 11/64): error {float(r):.3f} u^2")
report("tables-K-quarter (numerical)", r > Decimal(1) / 4, "same entry: error > u^2/4")
hi, lo = table("EXP2_64")[5]
r = table_ratio(hi + 1, lo, (Decimal(5) / 64 * LN2).exp())
report("tab-hi-ulp (numerical)", r > 1 + dec(U), f"EXP2_64[5] with hi + 1 ulp: error {float(r):.3e} u^2")
hi, lo = table("ATAN_C")[143]
PI = 16 * datan(Decimal(1) / 5) - 4 * datan(Decimal(1) / 239)
c = dec(Q(4) * (1 + Q(31, 32)))
r = table_ratio(hi, lo ^ (1 << 63), PI / 2 - datan(1 / c))
report("tab-lo-sign (numerical)", r > 1 + dec(U), f"ATAN_C[143] with lo negated: error {float(r):.3e} u^2")


# --- Step C5 of dot2_err, src/kernels.rs --------------------------------------
def c5_beta(n, e, shift=3, underflow=6.0 * 2.0**-1022, inflate=1.0 + 4.0 * 2.0**-52):
    a = float(n + shift) * 2.0**-53
    delta = a / (1.0 - 2.0 * a)
    return (delta * e + underflow) * inflate


def c5_bound(n, e):
    return Q(n + 3) * U / (1 - (2 * n + 5) * U) * Q(e) + n * ETA / 2


cases = [
    ("c5-inflate-1", 527222, float.fromhex("0x1.0b060d0bfff9ep-885"), dict(inflate=1.0)),
    ("c5-underflow-0", 1, 0.0, dict(underflow=0.0)),
    ("c5-terms-n+2", 1, 1.0, dict(shift=2)),
]
for name, n, e, mutation in cases:
    t = c5_bound(n, e)
    report(f"C5 original (n={n}, e={e.hex()})", Q(c5_beta(n, e)) >= t, "beta >= bound")
    report(name, Q(c5_beta(n, e, **mutation)) < t, "mutated beta < bound")

sys.exit(1 if failures else 0)
