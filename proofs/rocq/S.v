(** * Lemma S (a tiny addend, Chapter 11.11, (C5)) in binary64

    Statement ([lemma_S]). Let [a = (a_h, a_l)] be a normalized
    double-double ([a_h = RN(a_h + a_l)]) and [b] a binary64 number with
    [|b| <= 2^-10 u |a_h|], [u = 2^-53]. Algorithm A1 ([dd + f64],
    [impl Add<f64> for DoubleDouble] in [src/dd.rs]):

    1. [(s_h, s_l) = 2Sum(a_h, b)] ([eft::two_sum], five more roundings);
    2. [v = RN(a_l + s_l)];
    3. [(z_h, z_l) = Fast2Sum(s_h, v)],

    returns [z_h + z_l] with [|z_h + z_l - (a_h + a_l + b)| <= u² |a_h| (1 +
    2^-9)]. In fact [s_h = a_h], [s_l = b], and the only rounding error is
    that of step 2.

    Hypotheses: binary64 with subnormals, rounding to nearest even; no
    overflow is modelled (the roundings of Flocq's [FLT_exp] have no largest
    exponent); every rounded value here is at most [2 |a_h|] in magnitude, so
    [|a_h| <= 2^1022] excludes overflow. No lower bound on [|a_h|]: below
    [2^-1021] the addend [b] and the low part [a_l] are [0].

    Method: Rocq + Flocq. [s_h = a_h] because [a_h + b] is closer to [a_h]
    than half the spacing of binary64 numbers there (both are multiples of
    [2^(mag a_h - 54)]); [s_l = b] by Flocq's [TwoSum_correct]; the rounding
    of step 2 is relative ([relative_error_N_FLT]) or exact (a sum of two
    binary64 numbers below [2^-1022]); Fast2Sum is exact by Flocq. *)

From Stdlib Require Import Reals Psatz ZArith.
From Flocq Require Import Core Relative Pff2Flocq.
From XP Require Import Model M3 Lemmas.

Open Scope R_scope.

(** The constant of the bound, in units of [u² |a_h|]. *)
Definition S_K := 1 + pow2 (-9).

(** A1 as written in [src/dd.rs], with [eft::two_sum] spelled out. *)
Definition a1_steps (ah al b : R) :=
  let sh := RN (ah + b) in
  let a1 := RN (sh - b) in
  let b1 := RN (sh - a1) in
  let da := RN (ah - a1) in
  let db := RN (b - b1) in
  let sl := RN (da + db) in
  let v := RN (al + sl) in
  let zh := RN (sh + v) in
  let w := RN (zh - sh) in
  let zl := RN (v - w) in
  (sh, sl, v, zh, zl).

(** A nonzero binary64 number is at least [2^-1074] in magnitude. *)
Lemma fmt_ge_eta : forall z, fmt z -> z <> 0 -> pow2 (-1074) <= Rabs z.
Proof.
intros z Fz Z.
unfold generic_format, F2R, scaled_mantissa, cexp in Fz. cbn [Defs.Fnum Defs.Fexp] in Fz.
set (t := Ztrunc _) in Fz.
assert (Ht : t <> 0%Z) by (intro E; rewrite E, Rmult_0_l in Fz; contradiction).
rewrite Fz, Rabs_mult, (Rabs_pos_eq (bpow _ _)) by (apply Rlt_le, bpow_gt_0).
assert (1 <= Rabs (IZR t)) by (rewrite <- abs_IZR; apply IZR_le; lia).
assert (pow2 (-1074) <= bpow radix2 (FLT_exp (-1074) 53 (mag radix2 z))) by (apply pow2_le; unfold FLT_exp; lia).
pose proof (pow2_pos (-1074)). nra.
Qed.

(** Binary64 numbers at least [2^E] in magnitude are multiples of [2^(E - 52)]. *)
Lemma fmt_grid : forall z E, fmt z -> pow2 E <= Rabs z -> (-1022 <= E)%Z ->
  exists n, z = IZR n * pow2 (E - 52).
Proof.
intros z E Fz Hz HE.
assert (Hz0 : z <> 0) by (intro Z; rewrite Z, Rabs_R0 in Hz; pose proof (pow2_pos E); lra).
assert (Hmag : (E + 1 <= mag radix2 z)%Z).
{ apply mag_ge_bpow. replace (E + 1 - 1)%Z with E by ring. exact Hz. }
unfold generic_format, F2R, scaled_mantissa, cexp in Fz. cbn [Defs.Fnum Defs.Fexp] in Fz.
set (c := FLT_exp (-1074) 53 (mag radix2 z)) in Fz.
assert (Hc : (E - 52 <= c)%Z) by (unfold c, FLT_exp; lia).
set (t := Ztrunc _) in Fz.
exists (t * Zpower radix2 (c - (E - 52)))%Z.
rewrite Fz at 1. rewrite mult_IZR, IZR_Zpower by lia.
rewrite Rmult_assoc, <- pow2_plus. f_equal. f_equal. ring.
Qed.

Lemma RN_nearest : forall g z, fmt g -> Rabs (RN z - z) <= Rabs (g - z).
Proof.
intros g z Fg.
destruct (round_N_pt radix2 fexp (fun k => negb (Z.even k)) z) as [_ H].
apply H. exact Fg.
Qed.

Section LemmaS.

Variables ah al b : R.
Hypothesis Fah : fmt ah.
Hypothesis Fal : fmt al.
Hypothesis Fb : fmt b.
Hypothesis Nrm : ah = RN (ah + al).
Hypothesis Hb : Rabs b <= pow2 (-63) * Rabs ah.

Lemma lemma_S_main :
  let sh := RN (ah + b) in
  let a1 := RN (sh - b) in
  let b1 := RN (sh - a1) in
  let da := RN (ah - a1) in
  let db := RN (b - b1) in
  let sl := RN (da + db) in
  let v := RN (al + sl) in
  let zh := RN (sh + v) in
  let w := RN (zh - sh) in
  let zl := RN (v - w) in
  sh = ah /\ sl = b /\ zh + zl = ah + v /\
  Rabs (zh + zl - (ah + al + b)) <= pow2 (-106) * Rabs ah * S_K.
Proof.
intros sh a1 b1 da db sl v zh w zl.
set (u := pow2 (-53)).
assert (Hu0 : 0 < u) by apply pow2_pos.
assert (Hu : 1024 * u <= 1).
{ unfold u. replace 1024 with (pow2 10) by reflexivity. rewrite <- pow2_plus, <- pow2_0. apply pow2_le. lia. }
assert (U2 : pow2 (-106) = u * u) by (unfold u; rewrite <- pow2_plus; reflexivity).
assert (U63 : pow2 (-63) = u / 1024).
{ unfold u. replace (-63)%Z with (-10 + -53)%Z by reflexivity. rewrite pow2_plus.
  replace (pow2 (-10)) with (/ 1024) by reflexivity. field. }
assert (U9 : pow2 (-9) = / 512) by reflexivity.
rewrite U63 in Hb.
(* 2Sum is exact (Flocq) *)
assert (TS : sh + sl = ah + b).
{ pose proof (TwoSum_correct (-1074) 53 (fun z => negb (Z.even z)) eq_refl ltac:(lia)
    choice_NE_sym b ah Fb Fah) as T.
  rewrite (Rplus_comm b ah) in T. fold sh a1 b1 da db in T.
  rewrite (Rplus_comm db da) in T. fold sl in T. exact T. }
(* the Fast2Sum is exact once |v| <= |sh| (Flocq) *)
assert (F2S : Rabs v <= Rabs sh -> zh + zl = sh + v).
{ intros Hle. unfold zl, w, zh.
  replace (RN (sh + v) - sh) with (- (sh - RN (sh + v))) by ring.
  rewrite round_NE_opp.
  replace (v - - RN (sh - RN (sh + v))) with (v + RN (sh - RN (sh + v))) by ring.
  exact (Fast2Sum_correct (-1074) 53 (fun z => negb (Z.even z)) eq_refl
           ltac:(lia) choice_NE_sym sh v (fmt_RN _) (fmt_RN _) Hle). }
destruct (Rlt_or_le (Rabs ah) (pow2 (-1021))) as [Tiny|Big].
- (* tiny a_h: b = 0 and a_l = 0, everything is exact *)
  assert (B0 : b = 0).
  { destruct (Req_dec b 0) as [Z|Z]; [exact Z|exfalso].
    pose proof (fmt_ge_eta b Fb Z).
    assert (u / 1024 * Rabs ah < pow2 (-1074)).
    { apply Rle_lt_trans with (u / 1024 * pow2 (-1021)).
      - apply Rmult_le_compat_l; [lra|lra].
      - replace (u / 1024 * pow2 (-1021)) with (pow2 (-1084)).
        + apply bpow_lt. lia.
        + unfold u. replace (-1084)%Z with (-10 + (-53 + -1021))%Z by reflexivity.
          rewrite !pow2_plus. replace (pow2 (-10)) with (/ 1024) by reflexivity. field. }
    lra. }
  assert (Hx : Rabs (ah + al) < pow2 (-1021)).
  { destruct (Rlt_or_le (Rabs (ah + al)) (pow2 (-1021))) as [H|H]; [exact H|exfalso].
    assert (pow2 (-1021) <= Rabs (RN (ah + al))).
    { apply abs_round_ge_generic; [apply valid_exp_binary64|apply valid_rnd_N|apply fmt_pow2; lia|exact H]. }
    rewrite <- Nrm in H0. lra. }
  assert (A0 : al = 0).
  { destruct (Req_dec al 0) as [Z|Z]; [exact Z|exfalso].
    pose proof (fmt_ge_eta al Fal Z) as Ge.
    assert (Le : Rabs (RN (ah + al) - (ah + al)) <= / 2 * pow2 (-1074)).
    { rewrite <- (ulp_FLT_small radix2 (-1074) 53 (ah + al)) by exact Hx.
      apply error_le_half_ulp. exact valid_exp_binary64. }
    rewrite <- Nrm in Le. replace (ah - (ah + al)) with (- al) in Le by ring.
    rewrite Rabs_Ropp in Le. pose proof (pow2_pos (-1074)). lra. }
  assert (Esh : sh = ah) by (unfold sh; rewrite B0, Rplus_0_r; apply round_generic; [apply valid_rnd_N|exact Fah]).
  assert (Esl : sl = b) by lra.
  assert (Ev : v = 0) by (unfold v; rewrite Esl, A0, B0, Rplus_0_r, round_0 by apply valid_rnd_N; reflexivity).
  assert (Hz : zh + zl = ah + v) by (rewrite <- Esh; apply F2S; rewrite Ev, Rabs_R0; apply Rabs_pos).
  split; [exact Esh|split; [exact Esl|split; [exact Hz|]]].
  rewrite Hz, Ev, A0, B0. replace (ah + 0 - (ah + 0 + 0)) with 0 by ring.
  rewrite Rabs_R0. pose proof (Rabs_pos ah). pose proof (pow2_pos (-106)).
  assert (0 <= S_K) by (unfold S_K; pose proof (pow2_pos (-9)); lra).
  apply Rmult_le_pos; [apply Rmult_le_pos|]; lra.
- (* a_h at least 2^-1021 *)
  set (E := (mag radix2 ah - 2)%Z).
  assert (Hah0 : ah <> 0) by (intro Z; rewrite Z, Rabs_R0 in Big; pose proof (pow2_pos (-1021)); lra).
  assert (Hm1 : pow2 (E + 1) <= Rabs ah).
  { unfold E. replace (mag radix2 ah - 2 + 1)%Z with (mag radix2 ah - 1)%Z by ring.
    apply bpow_mag_le. exact Hah0. }
  assert (Hm2 : Rabs ah < pow2 (E + 2)).
  { unfold E. replace (mag radix2 ah - 2 + 2)%Z with (mag radix2 ah : Z) by ring. apply bpow_mag_gt. }
  assert (HE : (-1022 <= E)%Z).
  { assert (H : (-1021 < E + 2)%Z) by (apply lt_bpow with radix2; lra). lia. }
  assert (PE : pow2 (E + 1) = 2 * pow2 E) by (rewrite pow2_plus, pow2_1; ring).
  assert (PE2 : pow2 (E + 2) = 4 * pow2 E) by (rewrite pow2_plus, pow2_2; ring).
  pose proof (pow2_pos E) as P0.
  (* s_h = a_h: both are multiples of 2^(E-52), closer than that *)
  assert (Hsh1 : Rabs (sh - ah) <= 2 * Rabs b).
  { assert (H : Rabs (sh - (ah + b)) <= Rabs (ah - (ah + b))) by (apply RN_nearest; exact Fah).
    replace (ah - (ah + b)) with (- b) in H by ring. rewrite Rabs_Ropp in H.
    replace (sh - ah) with ((sh - (ah + b)) + b) by ring.
    pose proof (Rabs_triang (sh - (ah + b)) b). lra. }
  assert (Esh : sh = ah).
  { assert (Hsh2 : pow2 E <= Rabs sh).
    { pose proof (Rabs_triang_inv ah (ah - sh)) as T. replace (ah - (ah - sh)) with sh in T by ring.
      rewrite Rabs_minus_sym in T. assert (u / 1024 * Rabs ah <= Rabs ah / 4) by (clear - Hu Hu0; pose proof (Rabs_pos ah); nra).
      lra. }
    destruct (fmt_grid ah E Fah ltac:(lra) HE) as [na Ea].
    destruct (fmt_grid sh E (fmt_RN _) Hsh2 HE) as [ns Es].
    assert (Hd : Rabs (IZR (ns - na)) * pow2 (E - 52) < pow2 (E - 52)).
    { rewrite minus_IZR, <- (Rabs_pos_eq (pow2 (E - 52))) by (apply Rlt_le, pow2_pos).
      rewrite <- Rabs_mult, Rmult_minus_distr_r, <- Es, <- Ea, (Rabs_pos_eq (pow2 (E - 52))) by (apply Rlt_le, pow2_pos).
      apply Rle_lt_trans with (2 * Rabs b); [exact Hsh1|].
      assert (H2 : 2 * Rabs b <= u / 512 * Rabs ah) by lra.
      assert (H3 : u / 512 * Rabs ah < u / 512 * (4 * pow2 E)) by (apply Rmult_lt_compat_l; lra).
      replace (pow2 (E - 52)) with (pow2 E * pow2 (-52)) by (rewrite <- pow2_plus; f_equal; ring).
      replace (pow2 (-52)) with (2 * u) by (unfold u; replace 2 with (pow2 1) at 1 by reflexivity; rewrite <- pow2_plus; reflexivity).
      nra. }
    assert (Hn : ns = na).
    { assert (Rabs (IZR (ns - na)) < 1) by (pose proof (pow2_pos (E - 52)); nra).
      rewrite <- abs_IZR in H. apply lt_IZR in H. lia. }
    rewrite Es, Ea, Hn. reflexivity. }
  assert (Esl : sl = b) by lra.
  (* |a_l| <= u |a_h| / (1 - u) *)
  assert (Hal : Rabs al * (1 - u) <= u * Rabs ah).
  { assert (Hx : pow2 (-1022) <= Rabs (ah + al)).
    { destruct (Rle_or_lt (pow2 (-1022)) (Rabs (ah + al))) as [H|H]; [exact H|exfalso].
      assert (Rabs (RN (ah + al)) <= pow2 (-1022)) by (apply RN_abs_le; [lia|lra]).
      rewrite <- Nrm in H0. assert (pow2 (-1022) < pow2 (-1021)) by (apply bpow_lt; lia). lra. }
    pose proof (relative_error_N_FLT radix2 (-1074) 53 eq_refl (fun k => negb (Z.even k)) (ah + al) Hx) as R.
    replace (/ 2 * bpow radix2 (- (53) + 1)) with u in R
      by (unfold u; replace (- (53) + 1)%Z with (1 + -53)%Z by ring; rewrite pow2_plus, pow2_1; field).
    change (round radix2 (FLT_exp (-1074) 53) (Znearest (fun k => negb (Z.even k))) (ah + al)) with (RN (ah + al)) in R.
    rewrite <- Nrm in R. replace (ah - (ah + al)) with (- al) in R by ring. rewrite Rabs_Ropp in R.
    pose proof (Rabs_triang ah al). assert (u * Rabs (ah + al) <= u * (Rabs ah + Rabs al)) by (apply Rmult_le_compat_l; lra).
    lra. }
  (* step 2: relative error, or exact *)
  assert (Hv : Rabs (v - (al + b)) <= u * Rabs (al + b)).
  { unfold v. rewrite Esl.
    destruct (Rle_or_lt (pow2 (-1022)) (Rabs (al + b))) as [Hn|Hs].
    - pose proof (relative_error_N_FLT radix2 (-1074) 53 eq_refl (fun k => negb (Z.even k)) (al + b) Hn) as R.
      replace (/ 2 * bpow radix2 (- (53) + 1)) with u in R
        by (unfold u; replace (- (53) + 1)%Z with (1 + -53)%Z by ring; rewrite pow2_plus, pow2_1; field).
      exact R.
    - rewrite round_generic; [|apply valid_rnd_N|].
      + rewrite Rminus_diag, Rabs_R0. apply Rmult_le_pos; [lra|apply Rabs_pos].
      + replace (al + b) with (al - (- b)) by ring. apply fmt_sub_small; [exact Fal|apply generic_format_opp; exact Fb|].
        replace (al - - b) with (al + b) by ring. apply Rlt_le, Rlt_le_trans with (pow2 (-1022)); [exact Hs|apply pow2_le; lia]. }
  assert (Hab : Rabs (al + b) <= Rabs al + Rabs b) by apply Rabs_triang.
  assert (Hal' : Rabs al <= 2 * u * Rabs ah) by (clear - Hal Hu Hu0; pose proof (Rabs_pos al); pose proof (Rabs_pos ah); nra).
  assert (Hvsh : Rabs v <= Rabs sh).
  { rewrite Esh. pose proof (Rabs_triang_inv v (al + b)) as T.
    assert (u * Rabs (al + b) <= Rabs (al + b)) by (apply Rle_trans with (1 * Rabs (al + b)); [apply Rmult_le_compat_r; [apply Rabs_pos|lra]|lra]).
    assert (0 <= u * Rabs ah) by (apply Rmult_le_pos; [lra|apply Rabs_pos]).
    assert (Rabs (al + b) <= 3 * u * Rabs ah) by lra.
    assert (3 * u * Rabs ah <= Rabs ah / 4) by (clear - Hu Hu0; pose proof (Rabs_pos ah); nra).
    lra. }
  assert (Hz : zh + zl = ah + v) by (rewrite <- Esh; apply F2S; exact Hvsh).
  split; [exact Esh|split; [exact Esl|split; [exact Hz|]]].
  rewrite Hz. replace (ah + v - (ah + al + b)) with (v - (al + b)) by ring.
  apply Rle_trans with (u * Rabs (al + b)); [exact Hv|].
  rewrite U2.
  assert (A : Rabs al <= u * Rabs ah * (1 + / 1024)).
  { assert (u * Rabs ah <= (1 - u) * (u * Rabs ah * (1 + / 1024))).
    { assert (0 <= u * Rabs ah) by (apply Rmult_le_pos; [lra|apply Rabs_pos]).
      assert (Hu2 : 2048 * u <= 1).
      { unfold u. replace 2048 with (pow2 11) by reflexivity. rewrite <- pow2_plus, <- pow2_0. apply pow2_le. lia. }
      assert (1 <= (1 - u) * (1 + / 1024)) by lra. nra. }
    assert (0 < 1 - u) by lra.
    apply Rmult_le_reg_r with (1 - u); [lra|]. lra. }
  assert (B : Rabs al + Rabs b <= u * Rabs ah * (1 + / 512)) by lra.
  (* the proof needs S_K >= 1 + 2^-9 *)
  assert (HK : 1 + / 512 <= S_K) by (unfold S_K; rewrite ?U9; lra).
  apply Rle_trans with (u * (u * Rabs ah * (1 + / 512))); [apply Rmult_le_compat_l; lra|].
  replace (u * (u * Rabs ah * (1 + / 512))) with (u * u * Rabs ah * (1 + / 512)) by ring.
  apply Rmult_le_compat_l; [apply Rmult_le_pos; [nra|apply Rabs_pos]|exact HK].
Qed.

End LemmaS.

Theorem lemma_S : forall ah al b,
  fmt ah -> fmt al -> fmt b -> ah = RN (ah + al) -> Rabs b <= pow2 (-63) * Rabs ah ->
  let '(sh, sl, v, zh, zl) := a1_steps ah al b in
  sh = ah /\ sl = b /\ zh + zl = ah + v /\
  Rabs (zh + zl - (ah + al + b)) <= pow2 (-106) * Rabs ah * S_K.
Proof.
intros ah al b Fah Fal Fb Nrm Hb.
exact (lemma_S_main ah al b Fah Fal Fb Nrm Hb).
Qed.

Print Assumptions lemma_S.
