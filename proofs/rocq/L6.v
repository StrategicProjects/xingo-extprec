(** * Lemma L6 ([e ln 2], step L6 of Algorithm L, Chapter 11.11) in binary64

    Statement ([lemma_L6], and [lemma_L6_ln2] for [ln 2]). For an integer [e] with [1 <= |e| <= 2047] and
    any real [L] with [|A + B + C - L| <= 2^-157], where [A], [B], [C] are
    the three binary64 parts [LN2_SPLIT] of [ln 2] in [src/elementary/
    tables.rs], the computation of [e_ln2] in [src/elementary.rs]

      a = RN(e A); (p, q) = 2Prod(e, B); (s, t) = Fast2Sum(a, p);
      v = RN(t + RN(q + RN(e C)));  result from_sum(s, v) = s + v

    satisfies [|s + v - e L| <= (1 + 2^-40) u² |e L|] (the bound of Lemma
    L6), with [a], [q], the Fast2Sum and the final 2Sum exact.

    [lemma_L6_ln2] instantiates [L = ln 2]: [ln2_split] proves
    [|A + B + C - ln 2| <= 2^-157] with the [interval] tactic of Coq
    Interval (the gap is about [2^-157.3]).

    Method: Rocq + Flocq, relative error bounds of each rounding (or
    exactness of a sum of binary64 numbers below [2^-1022]). *)

From Stdlib Require Import Reals Psatz ZArith.
From Flocq Require Import Core Relative Mult_error Pff2Flocq.
From XP Require Import Model M3 Lemmas.
From Interval Require Import Tactic.

Open Scope R_scope.

(** [LN2_SPLIT], as integers times powers of two. *)
Definition A := IZR 3048493539143 * pow2 (-42).
Definition B := IZR 544487923021427 * pow2 (-93).
Definition C := IZR 8892529970223641 * pow2 (-155).

(** The constant of the bound, in units of [u² |e L|]. *)
Definition L6_K := 1 + pow2 (-40).

Definition l6_steps (E : R) :=
  let a := RN (E * A) in
  let p := RN (E * B) in
  let q := RN (E * B - p) in
  let s := RN (a + p) in
  let z := RN (s - a) in
  let t := RN (p - z) in
  let ec := RN (E * C) in
  let w := RN (q + ec) in
  let v := RN (t + w) in
  (a, p, q, s, t, ec, w, v).

Lemma RN_rel_or_exact : forall x y, fmt x -> fmt y ->
  Rabs (RN (x + y) - (x + y)) <= pow2 (-53) * Rabs (x + y).
Proof.
intros x y Fx Fy.
destruct (Rle_or_lt (pow2 (-1022)) (Rabs (x + y))) as [Hn|Hs].
- pose proof (relative_error_N_FLT radix2 (-1074) 53 eq_refl (fun k => negb (Z.even k)) (x + y) Hn) as R.
  replace (pow2 (-53)) with (/ 2 * bpow radix2 (- (53) + 1)); [exact R|].
  replace (- (53) + 1)%Z with (1 + -53)%Z by ring. rewrite pow2_plus, pow2_1. field.
- rewrite round_generic; [|apply valid_rnd_N|].
  + rewrite Rminus_diag, Rabs_R0. apply Rmult_le_pos; [apply Rlt_le, pow2_pos|apply Rabs_pos].
  + replace (x + y) with (x - (- y)) by ring. apply fmt_sub_small; [exact Fx|apply generic_format_opp; exact Fy|].
    replace (x - - y) with (x + y) by ring. apply Rlt_le, Rlt_le_trans with (pow2 (-1022)); [exact Hs|apply pow2_le; lia].
Qed.

Lemma RN_rel_normal : forall x, pow2 (-1022) <= Rabs x -> Rabs (RN x - x) <= pow2 (-53) * Rabs x.
Proof.
intros x Hn.
pose proof (relative_error_N_FLT radix2 (-1074) 53 eq_refl (fun k => negb (Z.even k)) x Hn) as R.
replace (pow2 (-53)) with (/ 2 * bpow radix2 (- (53) + 1)); [exact R|].
replace (- (53) + 1)%Z with (1 + -53)%Z by ring. rewrite pow2_plus, pow2_1. field.
Qed.

Lemma fmt_int64 : forall z f,
  (Z.abs z < 9007199254740992)%Z -> (-1074 <= f)%Z -> fmt (IZR z * pow2 f).
Proof.
intros z f Hz Hf. apply generic_format_FLT.
apply (FLT_spec _ _ _ _ (Float radix2 z f)); [reflexivity| |exact Hf].
simpl. exact Hz.
Qed.

Section L6.

Variable e : Z.
Hypothesis He : (1 <= Z.abs e <= 2047)%Z.
Variable L : R.
Hypothesis HL : Rabs (A + B + C - L) <= pow2 (-157).

Lemma lemma_L6_main :
  let E := IZR e in
  let a := RN (E * A) in
  let p := RN (E * B) in
  let q := RN (E * B - p) in
  let s := RN (a + p) in
  let z := RN (s - a) in
  let t := RN (p - z) in
  let ec := RN (E * C) in
  let w := RN (q + ec) in
  let v := RN (t + w) in
  a = E * A /\ q = E * B - p /\ s + t = a + p /\
  Rabs (s + v - E * L) <= L6_K * pow2 (-106) * Rabs (E * L).
Proof.
intros E a p q s z t ec w v.
(* the constants as rational numbers *)
assert (U : pow2 (-53) = / 9007199254740992) by reflexivity.
assert (HA : 0.693147 <= A <= 0.693148).
{ unfold A. replace (pow2 (-42)) with (/ 4398046511104) by reflexivity. lra. }
assert (HB : / 35184372088832 <= B <= / 8796093022208).
{ unfold B. replace (pow2 (-93)) with (/ 9903520314283042199192993792) by reflexivity. lra. }
assert (HC : 0 < C <= / 2535301200456458802993406410752).
{ unfold C. replace (pow2 (-155)) with (/ 45671926166590716193865151022383844364247891968) by reflexivity. lra. }
assert (H157 : pow2 (-157) = / 182687704666362864775460604089535377456991567872) by reflexivity.
(* the proof needs L6_K >= 1 + 2^-40 *)
assert (HK40 : 1 + / 1099511627776 <= L6_K).
{ unfold L6_K. try (replace (pow2 (-40)) with (/ 1099511627776) by reflexivity). lra. }
assert (U2 : pow2 (-106) = / 9007199254740992 * / 9007199254740992) by (rewrite <- U, <- pow2_plus; reflexivity).
rewrite H157 in HL.
(* |e| *)
set (K := Rabs E).
assert (HKe : K = IZR (Z.abs e)) by (unfold K, E; symmetry; apply abs_IZR).
assert (HK : 1 <= K <= 2047) by (rewrite HKe; split; apply IZR_le; lia).
(* formats *)
assert (FE : fmt E).
{ replace E with (IZR e * pow2 0) by (rewrite pow2_0; unfold E; ring). apply fmt_int64; lia. }
assert (FB : fmt B) by (unfold B; apply fmt_int64; lia).
(* step 1: a is exact *)
assert (Ha : a = E * A).
{ unfold a. apply round_generic; [apply valid_rnd_N|].
  replace (E * A) with (IZR (e * 3048493539143) * pow2 (-42)) by (unfold E, A; rewrite mult_IZR; ring).
  apply fmt_int64; [|lia]. rewrite Z.abs_mul. simpl. nia. }
assert (HaK : Rabs a = K * A) by (rewrite Ha, Rabs_mult, (Rabs_pos_eq A) by lra; reflexivity).
(* step 1: p and the exact q *)
assert (HEB : Rabs (E * B) = K * B) by (rewrite Rabs_mult, (Rabs_pos_eq B) by lra; reflexivity).
assert (KB : K * B <= K * / 8796093022208) by (apply Rmult_le_compat_l; lra).
assert (KB' : K * / 35184372088832 <= K * B) by (apply Rmult_le_compat_l; lra).
assert (KA : K * 0.693147 <= K * A <= K * 0.693148) by (split; apply Rmult_le_compat_l; lra).
assert (KC : 0 <= K * C <= K * / 2535301200456458802993406410752) by (split; [apply Rmult_le_pos|apply Rmult_le_compat_l]; lra).
assert (Hp : Rabs (p - E * B) <= / 9007199254740992 * (K * B)).
{ rewrite <- HEB, <- U. apply RN_rel_normal. rewrite HEB.
  replace (pow2 (-1022)) with (/ IZR (Z.pow_pos 2 1022)) by reflexivity. simpl. lra. }
assert (Hq : q = E * B - p).
{ unfold q. apply round_generic; [apply valid_rnd_N|].
  replace (E * B - p) with (- (RN (E * B) - E * B)) by (unfold p; ring).
  apply generic_format_opp.
  apply (mult_error_FLT radix2 (-1074) 53 ZnearestE E B FE FB).
  intros _. rewrite HEB. replace (bpow radix2 (-1074 + 2 * 53 - 1)) with (/ IZR (Z.pow_pos 2 969)) by reflexivity.
  simpl. lra. }
assert (Hqb : Rabs q <= / 9007199254740992 * (K * B)).
{ rewrite Hq. rewrite <- Rabs_Ropp. replace (- (E * B - p)) with (p - E * B) by ring. exact Hp. }
assert (Hpb : Rabs p <= K * B + / 9007199254740992 * (K * B)).
{ pose proof (Rabs_triang_inv p (E * B)) as T. rewrite HEB in T. lra. }
(* step 1: the Fast2Sum is exact *)
assert (Hpa : Rabs p <= Rabs a) by lra.
assert (Hst : s + t = a + p).
{ unfold t, z, s.
  replace (RN (a + p) - a) with (- (a - RN (a + p))) by ring.
  rewrite round_NE_opp.
  replace (p - - RN (a - RN (a + p))) with (p + RN (a - RN (a + p))) by ring.
  exact (Fast2Sum_correct (-1074) 53 (fun z => negb (Z.even z)) eq_refl
           ltac:(lia) choice_NE_sym a p (fmt_RN _) (fmt_RN _) Hpa). }
assert (Hap : Rabs (a + p) <= K * A + K * B + / 9007199254740992 * (K * B)).
{ pose proof (Rabs_triang a p). lra. }
assert (Ht : Rabs t <= / 9007199254740992 * Rabs (a + p)).
{ replace t with (- (s - (a + p))) by lra. rewrite Rabs_Ropp, <- U. unfold s. apply RN_rel_normal.
  pose proof (Rabs_triang_inv a (- p)) as T. rewrite Rabs_Ropp in T.
  replace (a - - p) with (a + p) in T by ring.
  replace (pow2 (-1022)) with (/ IZR (Z.pow_pos 2 1022)) by reflexivity. simpl. lra. }
(* step 2 *)
assert (HEC : Rabs (E * C) = K * C) by (rewrite Rabs_mult, (Rabs_pos_eq C) by lra; reflexivity).
assert (Hec : Rabs (ec - E * C) <= / 9007199254740992 * (K * C)).
{ rewrite <- HEC, <- U. apply RN_rel_normal. rewrite HEC.
  assert (C >= / IZR (Z.pow_pos 2 103)) by (unfold C; replace (pow2 (-155)) with (/ IZR (Z.pow_pos 2 155)) by reflexivity; simpl; lra).
  replace (pow2 (-1022)) with (/ IZR (Z.pow_pos 2 1022)) by reflexivity. simpl in *. nra. }
assert (Hw : Rabs (w - (q + ec)) <= / 9007199254740992 * Rabs (q + ec)).
{ rewrite <- U. apply RN_rel_or_exact; apply fmt_RN. }
assert (Hv : Rabs (v - (t + w)) <= / 9007199254740992 * Rabs (t + w)).
{ rewrite <- U. apply RN_rel_or_exact; apply fmt_RN. }
(* the error *)
assert (Id : s + v - E * L = (v - (t + w)) + (w - (q + ec)) + (ec - E * C) + E * (A + B + C - L)).
{ assert (s = a + p - t) by lra. rewrite H, Ha, Hq. ring. }
assert (HEL : Rabs (E * (A + B + C - L)) <= K * / 182687704666362864775460604089535377456991567872).
{ rewrite Rabs_mult. fold K. apply Rmult_le_compat_l; [apply Rabs_pos|exact HL]. }
assert (HLL : K * (A + B + C) - K * / 182687704666362864775460604089535377456991567872 <= Rabs (E * L)).
{ rewrite Rabs_mult. fold K.
  assert (A + B + C - / 182687704666362864775460604089535377456991567872 <= Rabs L).
  { pose proof (Rabs_triang_inv (A + B + C) (A + B + C - L)) as T.
    replace (A + B + C - (A + B + C - L)) with L in T by ring.
    rewrite (Rabs_pos_eq (A + B + C)) in T by lra. lra. }
  replace (K * (A + B + C) - K * / 182687704666362864775460604089535377456991567872)
    with (K * (A + B + C - / 182687704666362864775460604089535377456991567872)) by ring.
  apply Rmult_le_compat_l; [lra|exact H]. }
(* bounds of the intermediate quantities, linear in K*A, K*B, K*C *)
assert (Hecb : Rabs ec <= K * C + / 9007199254740992 * (K * C)).
{ pose proof (Rabs_triang_inv ec (E * C)) as T. rewrite HEC in T. lra. }
assert (Hqe : Rabs (q + ec) <= / 9007199254740992 * (K * B) + K * C + / 9007199254740992 * (K * C)).
{ pose proof (Rabs_triang q ec). lra. }
assert (Hwb : Rabs w <= Rabs (q + ec) + / 9007199254740992 * Rabs (q + ec)).
{ pose proof (Rabs_triang_inv w (q + ec)). lra. }
assert (Htw : Rabs (t + w) <= Rabs t + Rabs w) by apply Rabs_triang.
split; [exact Ha|split; [exact Hq|split; [exact Hst|]]].
rewrite Id.
apply Rle_trans with ((1 + / 1099511627776) * pow2 (-106) * Rabs (E * L)).
2:{ apply Rmult_le_compat_r; [apply Rabs_pos|]. apply Rmult_le_compat_r; [apply Rlt_le, pow2_pos|exact HK40]. }
rewrite U2.
apply Rle_trans with (Rabs (v - (t + w)) + Rabs (w - (q + ec)) + Rabs (ec - E * C) + Rabs (E * (A + B + C - L))).
{ pose proof (Rabs_triang ((v - (t + w)) + (w - (q + ec)) + (ec - E * C)) (E * (A + B + C - L))).
  pose proof (Rabs_triang ((v - (t + w)) + (w - (q + ec))) (ec - E * C)).
  pose proof (Rabs_triang (v - (t + w)) (w - (q + ec))). lra. }
assert (P : 0 <= Rabs (q + ec)) by apply Rabs_pos.
assert (P2 : 0 <= Rabs (a + p)) by apply Rabs_pos.
lra.
Qed.

End L6.

(** Lemma L6 for [e_ln2], with [ln 2] abstracted as [L]. *)
Theorem lemma_L6 : forall (e : Z) (L : R),
  (1 <= Z.abs e <= 2047)%Z -> Rabs (A + B + C - L) <= pow2 (-157) ->
  let '(a, p, q, s, t, ec, w, v) := l6_steps (IZR e) in
  a = IZR e * A /\ q = IZR e * B - p /\ s + t = a + p /\
  Rabs (s + v - IZR e * L) <= L6_K * pow2 (-106) * Rabs (IZR e * L).
Proof.
intros e L He HL.
exact (lemma_L6_main e He L HL).
Qed.

(** The result of [e_ln2] is [from_sum(s, v)], whose 2Sum ([eft::two_sum])
    is exact (Flocq's [TwoSum_correct]): the double-double returned has the
    value [s + v] of [lemma_L6]. *)
Lemma from_sum_exact : forall x y, fmt x -> fmt y ->
  let s := RN (x + y) in
  let a1 := RN (s - y) in
  let b1 := RN (s - a1) in
  let da := RN (x - a1) in
  let db := RN (y - b1) in
  s + RN (da + db) = x + y.
Proof.
intros x y Fx Fy s a1 b1 da db.
pose proof (TwoSum_correct (-1074) 53 (fun z => negb (Z.even z)) eq_refl ltac:(lia)
  choice_NE_sym y x Fy Fx) as T.
rewrite (Rplus_comm y x) in T. fold s a1 b1 da db in T.
rewrite (Rplus_comm db da) in T. exact T.
Qed.

(** The three parts of [LN2_SPLIT] are within [2^-157] of [ln 2]: a
    certified evaluation by Coq Interval. *)
Lemma ln2_split : Rabs (A + B + C - ln 2) <= pow2 (-157).
Proof.
unfold A, B, C.
replace (pow2 (-42)) with (/ 4398046511104) by reflexivity.
replace (pow2 (-93)) with (/ 9903520314283042199192993792) by reflexivity.
replace (pow2 (-155)) with (/ 45671926166590716193865151022383844364247891968) by reflexivity.
replace (pow2 (-157)) with (/ 182687704666362864775460604089535377456991567872) by reflexivity.
interval with (i_prec 300).
Qed.

(** Lemma L6, for [e ln 2]. *)
Theorem lemma_L6_ln2 : forall (e : Z),
  (1 <= Z.abs e <= 2047)%Z ->
  let '(a, p, q, s, t, ec, w, v) := l6_steps (IZR e) in
  a = IZR e * A /\ q = IZR e * B - p /\ s + t = a + p /\
  Rabs (s + v - IZR e * ln 2) <= L6_K * pow2 (-106) * Rabs (IZR e * ln 2).
Proof.
intros e He. exact (lemma_L6 e (ln 2) He ln2_split).
Qed.

Print Assumptions lemma_L6_ln2.
Print Assumptions from_sum_exact.
