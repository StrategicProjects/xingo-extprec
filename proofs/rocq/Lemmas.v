(** * Lemmas shared by the proofs of the double-double operations

    Facts about rounding to 53 bits ([RNX]) and in binary64 ([RN]) used by
    [M1.v], [D1.v] and [R.v]: error bounds below a power of two, the grid of
    binary64 numbers near 1, Sterbenz's lemma for either sign, exact small
    differences, the scaling of a rounding by a power of two with underflow,
    and the scaling of an operand of the safe range to one binade. *)

From Stdlib Require Import Reals Psatz ZArith.
From Flocq Require Import Core Relative Mult_error Sterbenz Div_sqrt_error.
From XP Require Import Model.

Open Scope R_scope.
Set Warnings "-notation-for-abbreviation".
Notation fmtX := (generic_format radix2 (FLX_exp 53)).

Lemma Rabs_div : forall a b, b <> 0 -> Rabs (a / b) = Rabs a / Rabs b.
Proof. intros a b _. unfold Rdiv. rewrite Rabs_mult, Rabs_inv. reflexivity. Qed.

Lemma div_mul_r : forall a b, 0 < b -> a / b * b = a.
Proof. intros a b H. field. lra. Qed.

(** ** Facts about rounding to 53 bits *)

Lemma fmtX_RNX : forall z, fmtX (RNX z).
Proof.
intros z. apply generic_format_round; [apply FLX_exp_valid; reflexivity|apply valid_rnd_N].
Qed.

Lemma fmtX_pow2 : forall e, fmtX (pow2 e).
Proof. intros e. apply generic_format_bpow. unfold FLX_exp. lia. Qed.

Lemma fmtX_int : forall k e, (Z.abs k < 9007199254740992)%Z -> fmtX (IZR k * pow2 e).
Proof.
intros k e Hk. apply generic_format_FLX.
apply (FLX_spec _ _ _ (Float radix2 k e)); [reflexivity|]. simpl. exact Hk.
Qed.

(** Below [2^e] in magnitude, the error is at most [2^(e-54)]. *)
Lemma RNX_err_pow : forall z e, Rabs z <= pow2 e -> Rabs (RNX z - z) <= pow2 (e - 54).
Proof.
intros z e Hz.
destruct (Req_dec (Rabs z) (pow2 e)) as [He|He].
- assert (Hf : fmtX z).
  { destruct (Rcase_abs z) as [Hn|Hp].
    - rewrite Rabs_left in He by exact Hn.
      replace z with (- pow2 e) by lra. apply generic_format_opp, fmtX_pow2.
    - rewrite Rabs_right in He by exact Hp. rewrite He. apply fmtX_pow2. }
  rewrite round_generic; [|apply valid_rnd_N|exact Hf].
  rewrite Rminus_diag, Rabs_R0. apply Rlt_le, pow2_pos.
- assert (Hlt : Rabs z < pow2 e) by lra.
  destruct (Req_dec z 0) as [Z0|Z0].
  { rewrite Z0, round_0, Rminus_0_r, Rabs_R0 by apply valid_rnd_N. apply Rlt_le, pow2_pos. }
  apply Rle_trans with (/ 2 * ulp radix2 (FLX_exp 53) z).
  { apply error_le_half_ulp. apply FLX_exp_valid. reflexivity. }
  rewrite ulp_neq_0 by exact Z0. unfold cexp, FLX_exp.
  assert (Hm : (mag radix2 z <= e)%Z) by (apply mag_le_bpow; [exact Z0|exact Hlt]).
  replace (pow2 (e - 54)) with (/ 2 * pow2 (e - 53)).
  + apply Rmult_le_compat_l; [lra|]. apply pow2_le. lia.
  + replace (e - 53)%Z with (1 + (e - 54))%Z by ring. rewrite pow2_plus, pow2_1. field.
Qed.

Lemma RNX_rel : forall z, Rabs (RNX z - z) <= pow2 (-53) * Rabs z.
Proof.
intros z.
pose proof (relative_error_N_FLX radix2 53 eq_refl (fun k => negb (Z.even k)) z) as H.
replace (pow2 (-53)) with (/ 2 * pow2 (-53 + 1)); [exact H|].
replace (-53 + 1)%Z with (1 + -53)%Z by ring. rewrite pow2_plus, pow2_1. field.
Qed.

Lemma RNX_abs_le : forall z b, fmtX b -> Rabs z <= b -> Rabs (RNX z) <= b.
Proof.
intros z b Hb Hz. apply abs_round_le_generic; [apply FLX_exp_valid; reflexivity|apply valid_rnd_N|exact Hb|exact Hz].
Qed.

Lemma RNX_abs_ge : forall z b, fmtX b -> b <= Rabs z -> b <= Rabs (RNX z).
Proof.
intros z b Hb Hz. apply abs_round_ge_generic; [apply FLX_exp_valid; reflexivity|apply valid_rnd_N|exact Hb|exact Hz].
Qed.

(** The binary64 grid just above 1. *)
Lemma grid_near_1 : forall z, fmtX z -> 1 <= Rabs z < 1 + 4 * pow2 (-53) ->
  Rabs z = 1 \/ Rabs z = 1 + 2 * pow2 (-53).
Proof.
intros z Hz Hr.
set (a := Rabs z) in *.
assert (Ha : fmtX a) by (apply generic_format_abs; exact Hz).
assert (Hmag : mag radix2 a = 1%Z :> Z).
{ apply mag_unique_pos. change (pow2 0 <= a < pow2 1). rewrite pow2_0, pow2_1.
  assert (4 * pow2 (-53) < 1).
  { replace 4 with (pow2 2) by reflexivity. rewrite <- pow2_plus, <- pow2_0. apply bpow_lt. lia. }
  lra. }
unfold generic_format, F2R, scaled_mantissa, cexp in Ha. cbn [Defs.Fnum Defs.Fexp] in Ha.
rewrite Hmag in Ha. unfold FLX_exp in Ha.
replace (- (1 - 53))%Z with 52%Z in Ha by reflexivity.
replace (1 - 53)%Z with (-52)%Z in Ha by reflexivity.
set (k := Ztrunc (a * pow2 52)) in Ha.
assert (Hk : IZR k = a * pow2 52).
{ rewrite Ha at 1. rewrite Rmult_assoc, <- pow2_plus. simpl. ring. }
assert (P52 : pow2 52 = IZR 4503599627370496) by reflexivity.
assert (Hu : pow2 (-53) * pow2 52 = / 2).
{ rewrite <- pow2_plus. reflexivity. }
assert (Hlo : (4503599627370496 <= k)%Z).
{ apply le_IZR. rewrite Hk, <- P52. pose proof (pow2_pos 52). nra. }
assert (Hhi : (k < 4503599627370498)%Z).
{ apply lt_IZR. rewrite Hk.
  replace (IZR 4503599627370498) with (pow2 52 + 2) by (rewrite P52, <- plus_IZR; reflexivity).
  pose proof (pow2_pos 52). nra. }
assert (Hk2 : k = 4503599627370496%Z \/ k = 4503599627370497%Z) by lia.
assert (Ha' : a = IZR k * pow2 (-52)) by exact Ha.
assert (H52 : pow2 (-52) = 2 * pow2 (-53)).
{ replace 2 with (pow2 1) at 1 by reflexivity. rewrite <- pow2_plus. reflexivity. }
destruct Hk2 as [E|E]; [left|right]; fold a; rewrite Ha', E.
- replace (IZR 4503599627370496) with (pow2 52) by reflexivity.
  rewrite <- pow2_plus. reflexivity.
- replace (IZR 4503599627370497) with (pow2 52 + 1) by (rewrite P52, <- plus_IZR; reflexivity).
  rewrite Rmult_plus_distr_r, <- pow2_plus, Rmult_1_l, H52. simpl. reflexivity.
Qed.

(** The constant of the bound, in units of [u² = 2^-106]. *)

(** ** Binary64 *)

(** Sterbenz's lemma, for operands of either sign. *)
Lemma sterbenz_near : forall a b, fmt a -> fmt b -> Rabs (a - b) <= Rabs b / 2 -> fmt (a - b).
Proof.
intros a b Fa Fb H.
destruct (Rle_or_lt 0 b) as [Hb|Hb].
- rewrite (Rabs_pos_eq b) in H by exact Hb.
  apply sterbenz; try exact Fa; try exact Fb; try typeclasses eauto.
  apply Rabs_le_inv in H. lra.
- rewrite (Rabs_left b) in H by exact Hb.
  replace (a - b) with (- ((- a) - (- b))) by ring. apply generic_format_opp.
  apply sterbenz; try (apply generic_format_opp; assumption); try typeclasses eauto.
  apply Rabs_le_inv in H. lra.
Qed.

(** Binary64 numbers are multiples of [2^-1074], and so is their difference;
    below [2^-1021] such a multiple is a binary64 number. *)
Lemma fmt_sub_small : forall a b, fmt a -> fmt b -> Rabs (a - b) <= pow2 (-1021) -> fmt (a - b).
Proof.
intros a b Fa Fb H.
apply generic_format_FLT_FIX; [exact prec_gt_0_53|exact H|].
apply generic_format_FIX_FLT in Fa. apply generic_format_FIX_FLT in Fb.
apply FIX_format_generic in Fa. apply FIX_format_generic in Fb.
destruct Fa as [[ma ea] Ea Xa]. destruct Fb as [[mb eb] Eb Xb]. simpl in Xa, Xb.
apply generic_format_FIX.
apply (FIX_spec _ _ _ (Float radix2 (ma - mb) (-1074))); [|reflexivity].
rewrite Ea, Eb. unfold F2R. cbn [Defs.Fnum Defs.Fexp]. rewrite Xa, Xb, minus_IZR. ring.
Qed.

(** Rounding in binary64 of a value scaled by [2^j], [j >= -960]: either
    [2^j] times a rounding to 53 bits, or (underflow) a value below [2^-62]
    rounded with an error of at most [2^-115] after scaling back. *)
Lemma RN_scaled : forall j z, (-960 <= j)%Z ->
  RN (pow2 j * z) = pow2 j * RNX z \/
  (Rabs z <= pow2 (-62) /\ Rabs (RN (pow2 j * z) * pow2 (- j) - z) <= pow2 (-115)).
Proof.
intros j z Hj.
assert (Hjj : pow2 j * pow2 (- j) = 1).
{ rewrite <- pow2_plus. replace (j + - j)%Z with 0%Z by ring. apply pow2_0. }
assert (Hn0 : 0 < pow2 (- j)) by apply pow2_pos.
assert (Hnj : pow2 (- j) <= pow2 960) by (apply pow2_le; lia).
assert (Hz : z = (pow2 j * z) * pow2 (- j)) by (transitivity ((pow2 j * pow2 (- j)) * z); [rewrite Hjj; ring|ring]).
destruct (Rle_or_lt (pow2 (-1022)) (Rabs (pow2 j * z))) as [Hn|Hu].
- left. rewrite RN_RNX by exact Hn. apply RNX_scale.
- right. split.
  + rewrite Hz, Rabs_mult, (Rabs_pos_eq (pow2 (- j))) by lra.
    replace (pow2 (-62)) with (pow2 (-1022) * pow2 960) by (rewrite <- pow2_plus; reflexivity).
    pose proof (Rabs_pos (pow2 j * z)). apply Rmult_le_compat; lra.
  + assert (He : Rabs (RN (pow2 j * z) - pow2 j * z) <= pow2 (-1075)).
    { apply Rle_trans with (/ 2 * ulp radix2 fexp (pow2 j * z));
        [apply error_le_half_ulp; exact valid_exp_binary64|].
      rewrite ulp_FLT_small; [|reflexivity|].
      - replace (pow2 (-1075)) with (/ 2 * pow2 (-1074)); [lra|].
        replace (-1075)%Z with (-1 + -1074)%Z by reflexivity. rewrite pow2_plus. reflexivity.
      - apply Rlt_le_trans with (pow2 (-1022)); [exact Hu|]. apply pow2_le. lia. }
    rewrite Hz at 2. rewrite <- Rmult_minus_distr_r, Rabs_mult, (Rabs_pos_eq (pow2 (- j))) by lra.
    replace (pow2 (-115)) with (pow2 (-1075) * pow2 960) by (rewrite <- pow2_plus; reflexivity).
    pose proof (Rabs_pos (RN (pow2 j * z) - pow2 j * z)). apply Rmult_le_compat; lra.
Qed.

(** A binary64 number in the safe range, written as [2^k] times a number of
    magnitude in [1, 2] that rounding to 53 bits leaves unchanged. *)
Lemma scale_operand : forall xh xl,
  xh = RN (xh + xl) -> pow2 (-480) <= Rabs xh <= pow2 480 ->
  let k := (mag radix2 xh - 1)%Z in
  let mx := (xh + xl) * pow2 (- k) in
  (-480 <= k <= 480)%Z /\ xh = pow2 k * RNX mx /\ xh + xl = pow2 k * mx /\
  1 <= Rabs (RNX mx) <= 2.
Proof.
intros xh xl Nrm Rng k mx.
assert (Hxh0 : xh <> 0).
{ intros H. rewrite H, Rabs_R0 in Rng. pose proof (pow2_pos (-480)). lra. }
assert (Hk1 : pow2 k <= Rabs xh) by (apply bpow_mag_le; exact Hxh0).
assert (Hk2 : Rabs xh < pow2 (k + 1)).
{ unfold k. replace (mag radix2 xh - 1 + 1)%Z with (mag radix2 xh : Z) by ring.
  apply bpow_mag_gt. }
assert (Hk : (-480 <= k <= 480)%Z).
{ split.
  - assert (-480 < k + 1)%Z; [|lia]. apply lt_bpow with radix2. lra.
  - apply le_bpow with radix2. lra. }
assert (Hkk : pow2 k * pow2 (- k) = 1).
{ rewrite <- pow2_plus. replace (k + - k)%Z with 0%Z by ring. apply pow2_0. }
assert (Hx : xh + xl = pow2 k * mx).
{ unfold mx. transitivity ((pow2 k * pow2 (- k)) * (xh + xl)); [rewrite Hkk; ring|ring]. }
assert (Hxbig : pow2 (-1022) <= Rabs (xh + xl)).
{ destruct (Rle_or_lt (pow2 (-1022)) (Rabs (xh + xl))) as [H|H]; [exact H|].
  assert (H' : Rabs (RN (xh + xl)) <= pow2 (-1022)) by (apply RN_abs_le; [lia|lra]).
  rewrite <- Nrm in H'.
  assert (pow2 (-1022) < pow2 (-480)) by (apply bpow_lt; lia). lra. }
assert (Hxhm : xh = pow2 k * RNX mx).
{ rewrite Nrm at 1. rewrite (RN_RNX _ Hxbig), Hx. exact (RNX_scale k mx). }
split; [exact Hk|split; [exact Hxhm|split; [exact Hx|]]].
rewrite Hxhm, Rabs_mult, (Rabs_pos_eq (pow2 k)) in Hk1, Hk2 by (apply Rlt_le, pow2_pos).
rewrite pow2_plus, pow2_1 in Hk2. pose proof (pow2_pos k). split; nra.
Qed.
