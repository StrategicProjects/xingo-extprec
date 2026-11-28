"""Generate rocq/Tables.v from src/elementary/tables.rs.

Usage: python3 -I proofs/tools/gen_tables.py <tables.rs> <L6.v>  > Tables.v

Reads every table of `tables.rs`, decodes each binary64 bit pattern to the
exact rational it denotes, and writes one Rocq statement per entry, proved
by Coq Interval:

* a double-double entry `(hi, lo)` of a nonzero value `c` satisfies
  `|(hi + lo)/c - 1| <= u^2 (1 + u)` (the "table entry" of Chapter 11.11),
  and an entry of the value 0 is `(0, 0)`, exactly;
* `LN2_64`: `|C1 + C2 + C3 - ln 2/64| <= 2^-166` (Algorithm E);
* `TWO_OVER_PI`, `PI_OVER_4`: the integer `W` of the words satisfies
  `W <= 2^k v < W + 1` (`v = 2/pi`, `k = 1408`; `v = pi/4`, `k = 320`).

`LN2_SPLIT` is the triple `A`, `B`, `C` of `rocq/L6.v`: the generator checks
that the definitions there denote the same three numbers (so L6 is about the
table of the code). `INV_LN2_64` carries no claim ("any nearby value
works") and is not stated.

The value of each table comes from its doc comment in `tables.rs`; the
generator checks the comment against the text it expects, so a change of
meaning stops the generation instead of producing a wrong statement. The
output is deterministic: `check.sh` compares it with the committed
`rocq/Tables.v`, so the proofs cannot go stale when a table changes.
"""
import re
import struct
import sys
from fractions import Fraction as Q
from math import factorial

# (doc comment, length, kind, value of entry i as a Rocq term, or None for "no entry")
SPEC = {
    "LN2_64": ("`ln 2 / 64` in three parts of 53 bits: `RN(c)`, `RN(c − p₁)`, `RN(c − p₁ − p₂)` (Algorithm E).", 3, "f64", None),
    "INV_LN2_64": ("`RN(64 / ln 2)`: only chooses the index `N` of Algorithm E (any nearby value works).", 1, "f64", None),
    "LN2_SPLIT": ("`ln 2` in three parts: `A` rounded to 42 bits (so that `e·A` is exact for `|e| < 2¹¹`), then `RN(ln 2 − A)`, `RN(ln 2 − A − B)` (Algorithm L, step L6).", 3, "f64", None),
    "EXP2_64": ("`2^(j/64)`, `j = 0, …, 63` (Algorithm E).", 64, "dd",
                lambda i: f"exp ({i} / 64 * ln 2)"),
    "EXP2_64_M1": ("`2^(j/64) − 1`, `j = 0, …, 63` (Algorithm M, large arguments).", 64, "dd",
                   lambda i: f"exp ({i} / 64 * ln 2) - 1"),
    "EXPM1_64": ("`e^(N/64) − 1`, `N = −31, …, 31` (index `N + 31`; Algorithm M, small arguments).", 63, "dd",
                 lambda i: f"exp ({lit(i - 31)} / 64) - 1"),
    "INV_FACT": ("`1/n!`, `n = 0, …, 33`.", 34, "dd", lambda i: f"/ {factorial(i)}"),
    "INV_INT": ("`1/n`, `n = 1, …, 41` (entry 0 unused).", 42, "dd", lambda i: None if i == 0 else f"/ {i}"),
    "LN_C": ("`ln(1 + j/64)`, `j = −18, …, 26` (index `j + 18`; Algorithm L).", 45, "dd",
             lambda i: f"ln (1 + {lit(i - 18)} / 64)"),
    "LN_2C": ("`ln(2(1 + j/64))`, `j = −18, …, 0` (index `j + 18`; Algorithm L, `e = 1`, `y < 1`).", 19, "dd",
              lambda i: f"ln (2 * (1 + {lit(i - 18)} / 64))"),
    "LN_C_2": ("`ln((1 + j/64)/2)`, `j = 0, …, 26` (Algorithm L, `e = −1`, `y ≥ 1`).", 27, "dd",
               lambda i: f"ln ((1 + {i} / 64) / 2)"),
    "ATAN_C": ("`atan(c)` for `c = 2^e (1 + (2i + 1)/32)`, `e = −6, …, 2`, `i = 0, …, 15` (index `16(e + 6) + i`; Algorithm T).", 144, "dd",
               lambda k: f"atan ({rat(Q(2) ** (k // 16 - 6) * (1 + Q(2 * (k % 16) + 1, 32)))})"),
    "TWO_OVER_PI": ("`⌊2^1408 · 2/π⌋`, big-endian 64-bit words: bit `i` of `2/π` (weight `2^−i`) is bit `1408 − i` of the integer (Algorithm R).", 22, "words", None),
    "PI_OVER_4": ("`⌊2^320 · π/4⌋`, big-endian 64-bit words (Algorithm R).", 5, "words", None),
    "FRAC_3PI_4": ("`3π/4` (the special case `atan2(±∞, −∞)`).", 1, "pair", lambda i: "3 * PI / 4"),
}


def lit(n):
    return f"({n})" if n < 0 else f"{n}"


def rat(q):
    return f"{q.numerator} / {q.denominator}"


def f64(bits):
    """The exact rational denoted by a finite binary64 bit pattern."""
    x = struct.unpack("<d", struct.pack("<Q", bits))[0]
    if x != x or x in (float("inf"), float("-inf")):
        sys.exit(f"not a finite binary64: {bits:#x}")
    return Q(*x.as_integer_ratio())


def term(q):
    """q = n / 2^k as a Rocq term."""
    n, d = q.numerator, q.denominator
    k = d.bit_length() - 1
    assert d == 1 << k, q
    return f"(IZR ({n}) / 2 ^ {k})"


def parse(src):
    tables = {}
    pat = re.compile(r"((?:^///[^\n]*\n)+)pub\(super\) const (\w+): ([^=]+)= (.*?);\n", re.M | re.S)
    for doc, name, ty, body in pat.findall(src):
        doc = " ".join(line[4:] for line in doc.strip().split("\n"))
        body = re.sub(r"//[^\n]*", "", body)
        nums = [int(h.replace("_", ""), 0) for h in re.findall(r"0x[0-9a-fA-F_]+|\b\d+\b", body)]
        tables[name] = (doc, ty.strip(), nums)
    return tables


def l6_constants(src):
    out = []
    for name in "ABC":
        m = re.search(rf"^Definition {name} := IZR (\d+) \* pow2 \((-?\d+)\)\.", src, re.M)
        if not m:
            sys.exit(f"L6.v: no definition of {name}")
        out.append(Q(int(m.group(1))) * Q(2) ** int(m.group(2)))
    return out


PRELUDE = """(** * The tables of Chapter 11.11 ([src/elementary/tables.rs])

    GENERATED by [proofs/tools/gen_tables.py] from [src/elementary/tables.rs]
    (and checked against [rocq/L6.v]); do not edit. [check.sh] regenerates
    this file and fails if it differs, so the statements are those of the
    tables of the current code.

    Statements. Every double-double entry [(hi, lo)] of a nonzero value [c]
    satisfies [|(hi + lo)/c - 1| <= u^2 (1 + u)], [u = 2^-53], the "table
    entry" of the chapter; an entry of the value 0 is [(0, 0)]. [LN2_64]:
    [|C1 + C2 + C3 - ln 2/64| <= 2^-166]. [TWO_OVER_PI], [PI_OVER_4]: [W <=
    2^k v < W + 1] for the integer [W] of the words. Each [hi], [lo] is the
    exact rational of its bit pattern (shown in the comment), decoded by the
    generator. [LN2_SPLIT] is proved in [L6.v] ([ln2_split]); the generator
    checks that [A], [B], [C] there are its three numbers. [INV_LN2_64]
    carries no claim.

    Not covered: that each entry is the *nearest* double-double (the bound
    proved is the one the chapter uses), and the use of the entries by the
    algorithms. Method: Coq Interval, with big-integer floats. *)

From Stdlib Require Import Reals.
From Interval Require Import Tactic.

Open Scope R_scope.

Definition TABLE_K := / 2 ^ 106 * (1 + / 2 ^ 53).

Lemma table_rel x c : c <> 0 -> Rabs (x / c - 1) <= TABLE_K -> Rabs (x - c) <= TABLE_K * Rabs c.
Proof.
  intros Hc H. replace (x - c) with ((x / c - 1) * c) by (field; exact Hc).
  rewrite Rabs_mult. apply Rmult_le_compat_r; [apply Rabs_pos | exact H].
Qed.

Ltac entry := unfold TABLE_K; interval with (i_prec 160).
Ltac zero_entry := unfold Rdiv; rewrite ?Rmult_0_l, ?Rplus_0_r, ?exp_0, ?ln_1; ring.
"""


def main():
    tables = parse(open(sys.argv[1], encoding="utf-8").read())
    l6 = l6_constants(open(sys.argv[2], encoding="utf-8").read())
    if set(tables) != set(SPEC):
        sys.exit(f"tables.rs: tables {sorted(set(tables) ^ set(SPEC))} unknown to the generator")
    out = [PRELUDE]
    lemmas = []
    for name, (doc, n, kind, value) in SPEC.items():
        tdoc, ty, nums = tables[name]
        if tdoc != doc:
            sys.exit(f"tables.rs: the comment of {name} changed:\n  {tdoc}\nexpected:\n  {doc}")
        per = {"dd": 2, "pair": 2, "f64": 1, "words": 1}[kind]
        if len(nums) != n * per:
            sys.exit(f"tables.rs: {name} has {len(nums) // per} entries, expected {n}")
        out.append(f"\n(** [{name}]: {doc} *)\n")
        if name == "LN2_SPLIT":
            parts = [f64(b) for b in nums]
            if parts != l6:
                sys.exit("L6.v: A, B, C differ from LN2_SPLIT of tables.rs")
            out.append("(* Proved in L6.v (ln2_split); A, B, C there are these three numbers. *)\n")
            continue
        if name == "INV_LN2_64":
            out.append("(* No claim. *)\n")
            continue
        if name == "LN2_64":
            c = [f64(b) for b in nums]
            out.append(f"(* {' '.join(f'{b:#018x}' for b in nums)} *)\n"
                       f"Lemma LN2_64_parts : Rabs ({term(c[0])} + {term(c[1])} + {term(c[2])} - ln 2 / 64) <= / 2 ^ 166.\n"
                       f"Proof. interval with (i_prec 300). Qed.\n")
            lemmas.append("LN2_64_parts")
            continue
        if kind == "words":
            k = 64 * n
            w = 0
            for x in nums:
                w = (w << 64) | x
            v = "2 / PI" if name == "TWO_OVER_PI" else "PI / 4"
            prec = k + 100
            out.append(f"Definition {name}_W := IZR {w}.\n"
                       f"Lemma {name}_floor : {name}_W <= {v} * 2 ^ {k} < {name}_W + 1.\n"
                       f"Proof. unfold {name}_W; split; interval with (i_prec {prec}). Qed.\n")
            lemmas.append(f"{name}_floor")
            continue
        for i in range(n):
            hi, lo = nums[2 * i], nums[2 * i + 1]
            c = value(i)
            if c is None:
                if (hi, lo) != (0, 0):
                    sys.exit(f"tables.rs: {name}[{i}] should be unused (0, 0)")
                continue
            lemma = f"{name}_{i}" if n > 1 else name
            x = f"{term(f64(hi))} + {term(f64(lo))}"
            out.append(f"(* ({hi:#018x}, {lo:#018x}) *)\n")
            if (hi, lo) == (0, 0):
                out.append(f"Lemma {lemma} : {x} = {c}.\nProof. zero_entry. Qed.\n")
            else:
                out.append(f"Lemma {lemma} : Rabs (({x}) / ({c}) - 1) <= TABLE_K.\nProof. entry. Qed.\n")
            lemmas.append(lemma)
    # One proof term that uses every statement, so that Print Assumptions
    # walks the dependencies once (one Print per lemma takes minutes).
    term_ = lemmas[-1]
    for name in reversed(lemmas[:-1]):
        term_ = f"conj {name}\n  ({term_})"
    out.append("\n(** Every statement above, for [Print Assumptions]. *)\n"
               f"Definition all_tables :=\n  {term_}.\n\nPrint Assumptions all_tables.\n")
    sys.stdout.write("".join(out))


main()
