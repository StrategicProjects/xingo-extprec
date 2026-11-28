#!/bin/sh
# Recheck the machine-checked proofs of xingo-extprec (see README.md).
#
#   1. Gappa proves the scaled cases of Algorithms M3 and R, writing Rocq
#      certificates; Rocq checks them.
#   2. Rocq checks Model.v, M3.v, M1.v, D1.v, R.v, S.v and L6.v (binary64
#      theorems for M3, M1, D1, R, Lemmas S and L6), Taylor.v (the
#      remainders of the truncated series of Chapter 11.11)
#      and C5.v (the bound of step C5 of dot2_err), and that the theorems depend on no
#      assumption besides the standard axioms of Rocq's real numbers.
#   3. Every mutant (a wrong constant or a wrong step) must be REJECTED.
#   Before 2, tools/gen_tables.py regenerates rocq/Tables.v from
#   src/elementary/tables.rs; the committed file must be identical (so the
#   table statements cannot go stale). Needs python3.
#
# Exit status 0 only if every proof is accepted and every mutant rejected.
# With --quick, steps 1-2 only (no mutants, no counterexamples).
# Needs `gappa` (1.8.x) and `rocq` (9.x) with Flocq and the Gappa support
# library on PATH, or an opam switch named by XINGO_PROOFS_SWITCH (default
# `xingo-proofs`). Scratch files go to proofs/_build (git-ignored).
set -u

# Modes: full (default; CI) and --quick (the proofs, the staleness check of
# Tables.v and the axioms, without the mutants and the counterexamples).
mode=full
case "${1:-}" in
  --quick) mode=quick ;;
  "") ;;
  *) echo "usage: check.sh [--quick]" >&2; exit 2 ;;
esac

here=$(cd "$(dirname "$0")" && pwd)
build="$here/_build"

if command -v gappa >/dev/null 2>&1 && command -v rocq >/dev/null 2>&1; then
  RUN=""
else
  RUN="opam exec --switch=${XINGO_PROOFS_SWITCH:-xingo-proofs} --"
fi

start=$(date +%s)
failures=0
ok()   { echo "  ok    $1"; }
bad()  { echo "  FAIL  $1"; failures=$((failures + 1)); }

rm -rf "$build"
mkdir -p "$build"
echo "== tools"
$RUN gappa --version 2>&1 | head -n 1
$RUN rocq --version 2>&1 | head -n 1

compile() { # compile <dir> <file.v>: Rocq-check one file with logical root XP
  (cd "$1" && $RUN rocq compile -R . XP "$2")
}

gappa_cert() { # gappa_cert <dir> <name> <script.g>: certificate + check
  $RUN gappa -Bcoq "$3" > "$1/$2.v" 2> "$1/$2.gappa.log" &&
    compile "$1" "$2.v" > "$1/$2.rocq.log" 2>&1 &&
    sh "$here/tools/mkunfold.sh" "$1/$2.v" "$2" &&
    compile "$1" "$2_unfold.v" >> "$1/$2.rocq.log" 2>&1
}

echo "== proofs"
for g in m3_normal m3_underflow r_normal_normal r_exact_normal r_normal_underflow r_exact_underflow; do
  if gappa_cert "$build" "$g" "$here/gappa/$g.g"; then
    ok "gappa/$g.g (Gappa proof, certificate checked by Rocq)"
  else
    bad "gappa/$g.g"; cat "$build/$g.gappa.log" "$build/$g.rocq.log" 2>/dev/null
  fi
done

tables_rs="$here/../src/elementary/tables.rs"
gen_tables() { # gen_tables <tables.rs> <L6.v> <out>
  python3 -I "$here/tools/gen_tables.py" "$1" "$2" > "$3" 2> "$3.err"
}
echo "== tables: rocq/Tables.v against src/elementary/tables.rs"
if gen_tables "$tables_rs" "$here/rocq/L6.v" "$build/Tables.gen.v"; then
  if cmp -s "$build/Tables.gen.v" "$here/rocq/Tables.v"; then
    ok "rocq/Tables.v is the generator's output for the current tables.rs and L6.v"
  else
    bad "rocq/Tables.v is stale: run python3 -I tools/gen_tables.py ../src/elementary/tables.rs rocq/L6.v > rocq/Tables.v"
    diff "$here/rocq/Tables.v" "$build/Tables.gen.v" | head -n 10
  fi
else
  bad "tools/gen_tables.py"; cat "$build/Tables.gen.v.err"
fi

cp "$here"/rocq/*.v "$build/"
allowed='ClassicalDedekindReals.sig_not_dec ClassicalDedekindReals.sig_forall_dec FunctionalExtensionality.functional_extensionality_dep Classical_Prop.classic classic'
for v in Model M3 Lemmas M1 D1 R S L6 Taylor Tables C5; do
  if compile "$build" "$v.v" > "$build/$v.log" 2>&1; then
    extra=""
    for a in $(sed -n 's/^\([A-Za-z_][A-Za-z0-9_.]*\) :.*/\1/p' "$build/$v.log"); do
      case " $allowed " in *" $a "*) ;; *)
        # The specifications of the primitive 63-bit integers of the Rocq
        # kernel, which Coq Interval computes with (L6.v, Taylor.v, Tables.v).
        case "$a" in PrimInt63.*|Uint63Axioms.*) ;; *) extra="$extra $a" ;; esac ;;
      esac
    done
    if [ -z "$extra" ]; then ok "rocq/$v.v"; else bad "rocq/$v.v depends on:$extra"; fi
  else
    bad "rocq/$v.v"; cat "$build/$v.log"
  fi
done

if [ "$mode" = full ]; then
# Mutants: <name>|<file>|<sed expression>|<what is wrong>
echo "== mutants (each must be rejected)"
mutants='m3-bound-2.5u2|gappa/m3_normal.g|s/\[-3b-106,3b-106\]/[-5b-107,5b-107]/|M3: claims 2.5u^2 instead of 3u^2
m3-no-factor-2|gappa/m3_normal.g|s/^v   = 2 \* m \* ml + cl1;/v   = m * ml + cl1;/;s/^ch + c - mx \* mx -> - (ml \* ml) + (c - v);/ch + c - mx * mx -> - (ml * ml) - m * ml + (c - v);/|M3 step 2: c = RN(x_h x_l + c_l1), the factor 2 dropped (hint adjusted to stay true)
m3-no-factor-2-stale-hint|gappa/m3_normal.g|s/^v   = 2 \* m \* ml + cl1;/v   = m * ml + cl1;/|M3 step 2 without the factor 2, hint left as is (now false): Gappa assumes hints, the Rocq side must refute
m1-bound-1.5u2|rocq/M1.v|s/^Definition M1_K := 2\./Definition M1_K := 3 \/ 2./|M1: claims 1.5u^2 instead of 2u^2
m1-no-cl1|rocq/M1.v|s/let c := RN (xl \* y + cl1) in/let c := RN (xl * y) in/g|M1 step 2: c_l3 = RN(x_l y), the error term c_l1 of 2Prod dropped
r-bound-3u2|gappa/r_normal_normal.g|s/\[-0x3.2p-106,0x3.2p-106\]/[-0x3p-106,0x3p-106]/|R: claims 3u^2 instead of 25/8 u^2
r-no-xl|gappa/r_normal_normal.g|s/^r2  = rnd(ml + r1); /r2  = rnd(r1);      /|R step 2: rho2 = RN(rho1), the low part x_l of the operand dropped
d1-bound-2.5u2|rocq/D1.v|s/^Definition D1_K := 3\./Definition D1_K := 5 \/ 2./|D1: claims 2.5u^2 instead of 3u^2
d1-no-xl|rocq/D1.v|s/let d := RN (dt + xl) in/let d := RN dt in/g|D1 step 2: delta = RN(delta_1), the low part x_l of the dividend dropped
s-bound-half|rocq/S.v|s/^Definition S_K := 1 + pow2 (-9)\./Definition S_K := \/ 2./|Lemma S: claims half of u^2 |a_h| instead of u^2 |a_h| (1 + 2^-9)
s-no-al|rocq/S.v|s/let v := RN (al + sl) in/let v := RN sl in/g|Lemma S, step 2 of A1: v = RN(s_l), the low part a_l dropped
l6-bound-quarter|rocq/L6.v|s/^Definition L6_K := 1 + pow2 (-40)\./Definition L6_K := \/ 4./|Lemma L6: claims a quarter of u^2 |e L| instead of (1 + 2^-40) u^2 |e L|
l6-no-q|rocq/L6.v|s/let w := RN (q + ec) in/let w := RN ec in/g|Lemma L6: q (the 2Prod error of e B) dropped from v
ln2-158|rocq/L6.v|s/^Lemma ln2_split : Rabs (A + B + C - ln 2) <= pow2 (-157)\./Lemma ln2_split : Rabs (A + B + C - ln 2) <= pow2 (-158)./;s/replace (pow2 (-157)) with (\/ 182687704666362864775460604089535377456991567872)/replace (pow2 (-158)) with (\/ 365375409332725729550921208179070754913983135744)/|L6: |A + B + C - ln 2| <= 2^-158 (false), Coq Interval must fail
exp-bound-2^-112|rocq/Taylor.v|s/^Definition EXP_K := \/ 2 ^ 111\./Definition EXP_K := \/ 2 ^ 112./|exp series (E3): claims 2^-112 |P| instead of 2^-111 |P|
exp-terms-10|rocq/Taylor.v|s/^Definition EXP_TERMS := 11%nat\./Definition EXP_TERMS := 10%nat./|exp series (E3): one term fewer (m up to 10)
expm1-bound-0.75|rocq/Taylor.v|s/^Definition EXPM1_K := \/ 2 ^ 114\./Definition EXPM1_K := 3 \/ 4 * \/ 2 ^ 114./|exp_m1 series (M1): claims 3/4 2^-114 |P| instead of 2^-114 |P|
expm1-terms-12|rocq/Taylor.v|s/^Definition EXPM1_TERMS := 13%nat\./Definition EXPM1_TERMS := 12%nat./|exp_m1 series (M1): one term fewer (m up to 12)
ln-bound-2^-115|rocq/Taylor.v|s/^Definition LN_K := \/ 2 ^ 114\./Definition LN_K := \/ 2 ^ 115./|ln series (L4): claims 2^-115 |L| instead of 2^-114 |L|
ln-terms-19|rocq/Taylor.v|s/^Definition LN_TERMS := 20%nat\./Definition LN_TERMS := 19%nat./|ln series (L4): one term fewer (m up to 19)
ln-tail-1|rocq/Taylor.v|s/^Definition LN_TAIL := \/ (1 - ZETA)\./Definition LN_TAIL := 1./|ln tail without the factor 1/(1 - zeta), as the chapter first wrote it (false for z < 0)
sin-bound-2^-123|rocq/Taylor.v|s/^Definition SIN_K := \/ 2 ^ 122\./Definition SIN_K := \/ 2 ^ 123./|sine kernel (S2): claims 2^-123 |sin r| instead of 2^-122 |sin r|
sin-terms-13|rocq/Taylor.v|s/^Definition SIN_TERMS := 14%nat\./Definition SIN_TERMS := 13%nat./|sine kernel (S2): one term fewer (m up to 13)
sinhalf-bound-0.9e-3|rocq/Taylor.v|s/^Definition SIN_HALF_K := \/ 1000 \* \/ 2 ^ 106\./Definition SIN_HALF_K := 9 \/ 10000 * \/ 2 ^ 106./|sin(r over 2) in the cosine kernel: claims 0.9e-3 u^2 instead of 1e-3 u^2
sinhalf-terms-10|rocq/Taylor.v|s/^Definition SIN_HALF_TERMS := 11%nat\./Definition SIN_HALF_TERMS := 10%nat./|sin(r over 2) in the cosine kernel: one term fewer (m up to 10)
atan-bound-2^-125|rocq/Taylor.v|s/^Definition ATAN_K := \/ 2 ^ 120\./Definition ATAN_K := \/ 2 ^ 125./|atan series (T1): claims 2^-125 |atan t| instead of 2^-120 |atan t|
atan-terms-8|rocq/Taylor.v|s/^Definition ATAN_TERMS := 9%nat\./Definition ATAN_TERMS := 8%nat./|atan series (T1): one term fewer (m up to 8)
tables-K-quarter|rocq/Tables.v|s/^Definition TABLE_K := \/ 2 ^ 106 \* (1 + \/ 2 ^ 53)\./Definition TABLE_K := \/ 2 ^ 108./|tables: claims u^2 over 4 instead of u^2 (1 + u) for every entry
c5-inflate-1|rocq/C5.v|s/^Definition INFLATE := 1 + pow2 (-50)\./Definition INFLATE := 1./|C5: INFLATE = 1 instead of 1 + 8u
c5-underflow-0|rocq/C5.v|s/^Definition UNDERFLOW := 6 \* pow2 (-1022)\./Definition UNDERFLOW := 0./|C5: UNDERFLOW = 0 instead of 3 eta / u
c5-terms-n+2|rocq/C5.v|s/let terms := RN (IZR (n + 3)) in/let terms := RN (IZR (n + 2)) in/|C5: a = (n + 2)u instead of (n + 3)u'
echo "$mutants" | while IFS='|' read -r name file expr what; do
  mdir="$build/mutant-$name"
  mkdir -p "$mdir"
  base=$(basename "$file")
  sed "$expr" "$here/$file" > "$mdir/$base"
  if cmp -s "$here/$file" "$mdir/$base"; then
    echo "  FAIL  $name: the mutation did not apply ($what)"; echo x >> "$build/mutant-failures"; continue
  fi
  case "$file" in
    gappa/*)
      # A Gappa rewriting hint is a hypothesis of the certificate (it is
      # discharged by `ring` in M3.v), so the mutant goes through the whole
      # chain: Gappa, the certificate, and the binary64 theorem.
      cert=$(basename "$base" .g)
      if ! $RUN gappa "$mdir/$base" > "$mdir/out.log" 2>&1; then
        echo "  ok    $name rejected by Gappa ($what)"
        sed 's/^/          gappa: /' "$mdir/out.log" | grep -v 'not trivially equal\|Difference:' | head -n 3
      else
        for f in "$build"/*.v; do
          case "$(basename "$f")" in "$cert.v"|"${cert}_unfold.v") ;; *) cp "$f" "$mdir/" ;; esac
        done
        for f in "$build"/*.vo; do
          case "$(basename "$f")" in "$cert.vo"|"${cert}_unfold.vo"|M3.vo|R.vo) ;; *) cp "$f" "$mdir/" ;; esac
        done
        glue=M3.v; case "$cert" in r_*) glue=R.v ;; esac
        if gappa_cert "$mdir" "$cert" "$mdir/$base" && compile "$mdir" "$glue" > "$mdir/glue.log" 2>&1; then
          echo "  FAIL  $name ACCEPTED ($what)"; echo x >> "$build/mutant-failures"
        else
          echo "  ok    $name accepted by Gappa alone, rejected by Rocq ($what)"
          grep -h -m 2 -E '^(File|Error)' "$mdir/glue.log" "$mdir/$cert.rocq.log" 2>/dev/null | sed 's/^/          rocq: /'
        fi
      fi ;;
    rocq/*)
      for f in "$build"/*.vo "$build"/*.v; do
        case "$(basename "$f")" in "$base"|"${base}o") ;; *) cp "$f" "$mdir/" ;; esac
      done
      if compile "$mdir" "$base" > "$mdir/out.log" 2>&1; then
        echo "  FAIL  $name ACCEPTED ($what)"; echo x >> "$build/mutant-failures"
      else
        echo "  ok    $name rejected ($what)"
        grep -B 1 -A 2 -m 1 '^Error' "$mdir/out.log" | sed 's/^/          rocq: /'
      fi ;;
  esac
done
if [ -f "$build/mutant-failures" ]; then
  failures=$((failures + $(wc -l < "$build/mutant-failures")))
fi

# Mutants of the sources of Tables.v: <name>|<tables.rs or L6.v>|<sed>|<what>.
# Each must be caught: either the generator refuses, or its output differs
# from rocq/Tables.v (the staleness check above) and Rocq rejects it.
echo "== mutants of the tables (each must be caught)"
tmutants='tab-hi-ulp|tables.rs|s/0x3ff0_e3ec_32d3_d1a2/0x3ff0_e3ec_32d3_d1a3/|EXP2_64[5]: hi one ulp too large
tab-lo-sign|tables.rs|s/0x3c9e_d22a_bd9c_91bc/0xbc9e_d22a_bd9c_91bc/|ATAN_C[143]: the sign of lo flipped
tab-meaning|tables.rs|s#^/// `2^(j/64)`, `j = 0, …, 63` (Algorithm E).#/// `2^(j/32)`, `j = 0, …, 63` (Algorithm E).#|EXP2_64: the comment names another value
tab-l6-c|L6.v|s/^Definition C := IZR 8892529970223641 \* pow2 (-155)\./Definition C := IZR 8892529970223643 * pow2 (-155)./|L6.v: C is no longer LN2_SPLIT[2]'
echo "$tmutants" | while IFS='|' read -r name file expr what; do
  mdir="$build/mutant-$name"
  mkdir -p "$mdir"
  cp "$tables_rs" "$mdir/tables.rs"; cp "$here/rocq/L6.v" "$mdir/L6.v"
  sed "$expr" "$mdir/$file" > "$mdir/$file.new" && mv "$mdir/$file.new" "$mdir/$file"
  case "$file" in tables.rs) orig="$tables_rs" ;; *) orig="$here/rocq/L6.v" ;; esac
  if cmp -s "$orig" "$mdir/$file"; then
    echo "  FAIL  $name: the mutation did not apply ($what)"; echo x >> "$build/tmutant-failures"; continue
  fi
  if ! gen_tables "$mdir/tables.rs" "$mdir/L6.v" "$mdir/Tables.v"; then
    echo "  ok    $name refused by the generator ($what)"
    sed 's/^/          gen: /' "$mdir/Tables.v.err" | head -n 2
    continue
  fi
  if cmp -s "$mdir/Tables.v" "$here/rocq/Tables.v"; then
    echo "  FAIL  $name not seen by the staleness check ($what)"; echo x >> "$build/tmutant-failures"; continue
  fi
  if (cd "$mdir" && $RUN rocq compile Tables.v > out.log 2>&1); then
    echo "  FAIL  $name: stale, and the regenerated Tables.v is ACCEPTED ($what)"; echo x >> "$build/tmutant-failures"
  else
    echo "  ok    $name: stale, and the regenerated Tables.v is rejected ($what)"
    grep -B 1 -A 2 -m 1 '^Error' "$mdir/out.log" | sed 's/^/          rocq: /'
  fi
done
if [ -f "$build/tmutant-failures" ]; then
  failures=$((failures + $(wc -l < "$build/tmutant-failures")))
fi

echo "== counterexamples to the mutated statements (exact rationals)"
if command -v python3 >/dev/null 2>&1 && python3 -I -c 'import math; math.fma' 2>/dev/null; then
  python3 -I "$here/mutants/counterexamples.py" || failures=$((failures + 1))
else
  echo "  skipped: needs python3 >= 3.13 (math.fma)"
fi

else
  echo "== quick mode: mutants and counterexamples skipped (run without --quick for them)"
fi
echo "== $(( $(date +%s) - start )) s"
if [ "$failures" -ne 0 ]; then
  echo "FAILED: $failures check(s)"
  exit 1
fi
if [ "$mode" = full ]; then echo "all proofs accepted, all mutants rejected"; else echo "all proofs accepted (quick: mutants not run)"; fi
