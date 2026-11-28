(** * Algorithm D1 ([dd / f64], DWDivFP3, Chapter 11.2) in binary64

    Statement ([D1_binary64] at the end). Let [x_h], [x_l], [y] be binary64
    numbers with [x_h = RN(x_h + x_l)] and [x_h], [y] in the safe range
    ([2^-480 <= |x_h|, |y| <= 2^480]). Let the steps of D1 be, as in
    [impl Div<f64> for DoubleDouble] ([src/dd.rs]):

    1. [t_h = RN(x_h / y)]; [π_h = RN(t_h y)]; [π_l = RN(t_h y - π_h)];
    2. [δ_h = RN(x_h - π_h)]; [δ' = RN(δ_h - π_l)]; [δ = RN(δ' + x_l)];
    3. [t_l = RN(δ / y)]; [z_h = RN(t_h + t_l)]; [w = RN(z_h - t_h)];
       [z_l = RN(t_l - w)].

    Then [|z_h + z_l - x / y| <= 3u² |x / y|] (the bound [3u²] of
    [ERROR_BOUNDS]; [D1_K = 3]); [π_l], [δ_h], [δ'] and the Fast2Sum are exact,
    [z_h = RN(z_h + z_l)], and every rounded intermediate result is at most
    [2^965] in magnitude.

    Method. Gappa 1.8.3 does not reach [3u²] here (about [4.3u²] with fine
    dichotomies), so the proof is in Rocq + Flocq. Scaled to one binade of
    [x_h] ([m]) and of [y] ([my]), with [q = m / my], [w1 = m - t_h my] (the
    exact remainder, [δ'] after scaling) and [w2 = w1 + x_l]:

      t_h + t_l - x / y = e3 + e2 / my,   e2 = RN(w2) - w2,   e3 = t_l - δ / my,

    and the bound follows from a case analysis on [|w2|] (below [u], in
    [[u, 2u)], at least [2u]), using that [|t_h - q| <= u / 2] when
    [|q| < 1], that [w2 >= 2u] forces [|q| >= 1], and, when [|y|] scaled is
    [1] or [1 + 2u], the exact values of the binary64 grid. The roundings of
    [δ] and [t_l] may underflow in the safe range; the scaled core
    ([d1_core]) takes them as "rounding to 53 bits, or an absolute error at
    most [2^-115] of a value at most [2^-61]", and the binary64 theorem
    derives that from the safe range. *)

From Stdlib Require Import Reals Psatz ZArith.
From Flocq Require Import Core Relative Mult_error Sterbenz Div_sqrt_error Pff2Flocq.
From XP Require Import Model M3 M1.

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
Definition D1_K := 3.

(** ** The scaled core

    [m = RNX mx] and [my] are the operands scaled to [[1, 2)]; [d] and [tl]
    are the results of steps 2 and 3, each a rounding to 53 bits or, when
    the binary64 operation underflows, a tiny absolute error. *)

Lemma d1_core : forall mx my d tl,
  1 <= Rabs (RNX mx) < 2 -> fmtX my -> 1 <= Rabs my < 2 ->
  let m := RNX mx in
  let th := RNX (m / my) in
  let w2 := (m - th * my) + (mx - m) in
  (d = RNX w2 \/ (Rabs w2 <= pow2 (-62) /\ Rabs (d - w2) <= pow2 (-115))) ->
  (tl = RNX (d / my) \/ (Rabs (d / my) <= pow2 (-61) /\ Rabs (tl - d / my) <= pow2 (-115))) ->
  Rabs (th + tl - mx / my) <= D1_K * pow2 (-106) * Rabs (mx / my) /\
  / 2 <= Rabs th <= 2 /\ Rabs tl <= pow2 (-50).
Proof.
intros mx my d tl Hm Fy Hy m th w2 Rd Rt.
set (u := pow2 (-53)).
assert (Hu0 : 0 < u) by apply pow2_pos.
assert (Hu : 1024 * u <= 1).
{ unfold u. replace 1024 with (pow2 10) by reflexivity. rewrite <- pow2_plus, <- pow2_0. apply pow2_le. lia. }
assert (U2 : pow2 (-106) = u * u) by (unfold u; rewrite <- pow2_plus; reflexivity).
assert (U1 : pow2 (-52) = 2 * u) by (unfold u; replace 2 with (pow2 1) at 1 by reflexivity; rewrite <- pow2_plus; reflexivity).
assert (U51 : pow2 (-51) = 4 * u) by (unfold u; replace 4 with (pow2 2) by reflexivity; rewrite <- pow2_plus; reflexivity).
assert (U50 : pow2 (-50) = 8 * u) by (unfold u; replace 8 with (pow2 3) by reflexivity; rewrite <- pow2_plus; reflexivity).
assert (U54 : pow2 (-54) = u / 2) by (unfold u; replace (-54)%Z with (-1 + -53)%Z by reflexivity; rewrite pow2_plus; replace (pow2 (-1)) with (/ 2) by reflexivity; field).
assert (U105 : pow2 (-105) = 2 * (u * u)) by (unfold u; replace 2 with (pow2 1) at 1 by reflexivity; rewrite <- !pow2_plus; reflexivity).
assert (U107 : pow2 (-107) = (u * u) / 2) by (unfold u; replace (-107)%Z with (-1 + (-53 + -53))%Z by reflexivity; rewrite !pow2_plus; replace (pow2 (-1)) with (/ 2) by reflexivity; field).
assert (U115 : pow2 (-115) <= (u * u) / 256).
{ replace ((u * u) / 256) with (pow2 (-114)).
  - apply pow2_le. lia.
  - unfold u. replace (-114)%Z with (-8 + (-53 + -53))%Z by reflexivity. rewrite !pow2_plus.
    replace (pow2 (-8)) with (/ 256) by reflexivity. field. }
assert (Huu1 : u * u <= u / 1024) by (clear - Hu0 Hu; nra).
assert (U61 : pow2 (-61) < u / 2).
{ rewrite <- U54. apply bpow_lt. lia. }
assert (U62 : pow2 (-62) < u / 2).
{ rewrite <- U54. apply bpow_lt. lia. }
(* the operands *)
assert (Fm : fmtX m) by apply fmtX_RNX.
assert (Hmy0 : my <> 0) by (intro H; rewrite H, Rabs_R0 in Hy; lra).
set (q := m / my).
assert (Hq : m = q * my) by (unfold q; field; exact Hmy0).
assert (Hqa : Rabs m = Rabs q * Rabs my) by (rewrite Hq, Rabs_mult; reflexivity).
assert (HqR : / 2 <= Rabs q <= 2).
{ fold m in Hm. clear - Hqa Hm Hy. split; nra. }
(* |x_l| <= u: |mx| <= 2 because RNX mx < 2 in magnitude *)
assert (Hmx2 : Rabs mx <= 2).
{ destruct (Rle_or_lt (Rabs mx) 2) as [H|H]; [exact H|].
  assert (2 <= Rabs m) by (apply RNX_abs_ge; [replace 2 with (pow2 1) by reflexivity; apply fmtX_pow2|lra]).
  fold m in Hm. lra. }
set (ml := mx - m).
assert (Hml : Rabs ml <= u).
{ unfold ml, m. rewrite <- Rabs_Ropp, Ropp_minus_distr.
  replace u with (pow2 (1 - 54)) by reflexivity. apply RNX_err_pow.
  replace (pow2 1) with 2 by reflexivity. exact Hmx2. }
(* t_h *)
assert (Hth : Rabs (th - q) <= u).
{ replace u with (pow2 (1 - 54)) by reflexivity. apply RNX_err_pow.
  replace (pow2 1) with 2 by reflexivity. lra. }
assert (Hth1 : Rabs q <= 1 -> Rabs (th - q) <= u / 2).
{ intros H. rewrite <- U54. replace (-54)%Z with (0 - 54)%Z by reflexivity. apply RNX_err_pow.
  rewrite pow2_0. exact H. }
assert (Hthr : / 2 <= Rabs th <= 2).
{ split.
  - apply RNX_abs_ge; [replace (/ 2) with (pow2 (-1)) by reflexivity; apply fmtX_pow2|fold q; lra].
  - apply RNX_abs_le; [replace 2 with (pow2 1) by reflexivity; apply fmtX_pow2|fold q; lra]. }
set (w1 := m - th * my).
assert (Hw1 : Rabs w1 = Rabs my * Rabs (th - q)).
{ unfold w1. rewrite Hq. replace (q * my - th * my) with (- (my * (th - q))) by ring.
  rewrite Rabs_Ropp, Rabs_mult. reflexivity. }
assert (Hw1u : Rabs w1 <= 2 * u) by (rewrite Hw1; pose proof (Rabs_pos (th - q)) as P; clear - Hy Hth P Hu0; nra).
fold w1 ml in w2.
assert (Hw2 : w2 = w1 + ml) by reflexivity.
(* the error: th + tl - mx/my = e3 + e2 / my *)
set (e2 := d - w2).
set (e3 := tl - d / my).
assert (HN : th + tl - mx / my = e3 + e2 / my).
{ unfold e3, e2. rewrite Hw2. unfold w1, ml. field. exact Hmy0. }
assert (Hmy : 0 < Rabs my) by lra.
(* the proof needs the constant to be at least 3 (case B below is tight) *)
assert (HK : 3 <= D1_K) by (unfold D1_K; lra).
assert (Hgoal : forall S, Rabs my * Rabs e3 + Rabs e2 <= S -> S <= 3 * (u * u) * Rabs mx ->
          Rabs (th + tl - mx / my) <= D1_K * pow2 (-106) * Rabs (mx / my)).
{ intros S H1 H2.
  assert (H2' : S <= D1_K * (u * u) * Rabs mx).
  { apply Rle_trans with (3 * (u * u) * Rabs mx); [exact H2|].
    apply Rmult_le_compat_r; [apply Rabs_pos|]. apply Rmult_le_compat_r; [apply Rlt_le, Rmult_lt_0_compat; lra|exact HK]. }
  clear H2. rename H2' into H2.
  rewrite HN, U2, Rabs_div by exact Hmy0.
  assert (Hle : Rabs (e3 + e2 / my) <= Rabs e3 + Rabs e2 / Rabs my).
  { apply Rle_trans with (Rabs e3 + Rabs (e2 / my)); [apply Rabs_triang|].
    rewrite Rabs_div by exact Hmy0. lra. }
  apply Rle_trans with (Rabs e3 + Rabs e2 / Rabs my); [exact Hle|].
  apply Rmult_le_reg_r with (Rabs my); [exact Hmy|].
  replace ((Rabs e3 + Rabs e2 / Rabs my) * Rabs my) with (Rabs my * Rabs e3 + Rabs e2) by (field; lra).
  replace (D1_K * (u * u) * (Rabs mx / Rabs my) * Rabs my) with (D1_K * (u * u) * Rabs mx) by (field; lra).
  lra. }
(* bounds on e3 when t_l is a rounding: |my| |e3| <= u |d| *)
assert (He3rel : tl = RNX (d / my) -> Rabs my * Rabs e3 <= u * Rabs d).
{ intros E. unfold e3. rewrite E.
  apply Rle_trans with (Rabs my * (u * Rabs (d / my))).
  - apply Rmult_le_compat_l; [lra|apply RNX_rel].
  - rewrite Rabs_div by exact Hmy0. right. field. lra. }
assert (Hmxlo : Rabs m - u <= Rabs mx).
{ replace mx with (m + ml) by (unfold ml; ring).
  pose proof (Rabs_triang_inv m (- ml)). rewrite Rabs_Ropp in H.
  replace (m - - ml) with (m + ml) in H by ring. lra. }
fold m in Hm.
assert (Huu : 0 < u * u) by (apply Rmult_lt_0_compat; lra).
split; [|split; [exact Hthr|]].
2:{ (* |tl| <= 2^-50 *)
  assert (Hd : Rabs d <= 4 * u).
  { destruct Rd as [E|[Hs He]].
    - rewrite E. apply RNX_abs_le; [rewrite <- U51; apply fmtX_pow2|].
      rewrite Hw2. pose proof (Rabs_triang w1 ml). lra.
    - pose proof (Rabs_triang_inv d w2). lra. }
  assert (Hdy : Rabs (d / my) <= 4 * u).
  { rewrite Rabs_div by exact Hmy0. unfold Rdiv.
    apply Rle_trans with (Rabs d * 1); [|lra].
    apply Rmult_le_compat_l; [apply Rabs_pos|]. rewrite <- Rinv_1. apply Rinv_le_contravar; lra. }
  destruct Rt as [E|[Hs He]].
  - rewrite E, U50. apply RNX_abs_le; [rewrite <- U50; apply fmtX_pow2|lra].
  - rewrite U50. pose proof (Rabs_triang_inv tl (d / my)). lra. }
(* the case analysis on |w2| *)
destruct (Rlt_or_le (Rabs w2) u) as [CA|CBC].
- (* case A: |w2| < u, slack everywhere *)
  assert (He2 : Rabs e2 <= u * u / 2).
  { unfold e2. destruct Rd as [E|[Hs He]].
    - rewrite E, <- U107. replace (-107)%Z with (-53 - 54)%Z by reflexivity.
      apply RNX_err_pow. fold u. lra.
    - lra. }
  assert (Hd : Rabs d <= u + u * u / 2) by (unfold e2 in He2; pose proof (Rabs_triang_inv d w2); lra).
  assert (He3 : Rabs my * Rabs e3 <= 2 * u * (u + u * u / 2) + 2 * (u * u / 256)).
  { destruct Rt as [E|[Hs He]].
    - apply Rle_trans with (u * Rabs d); [exact (He3rel E)|].
      apply Rle_trans with (u * (u + u * u / 2)); [apply Rmult_le_compat_l; lra|].
      clear - Hu0 Huu. nra.
    - unfold e3. assert (H0 : Rabs (tl - d / my) <= u * u / 256) by lra.
      pose proof (Rabs_pos (tl - d / my)) as P. clear - H0 P Hy Huu Hu0. nra. }
  apply (Hgoal (2 * u * (u + u * u / 2) + 2 * (u * u / 256) + u * u / 2)); [lra|].
  assert (Hmx1 : 1 - u <= Rabs mx) by lra. clear - Hmx1 Hu0 Hu. nra.
- destruct (Rlt_or_le (Rabs w2) (2 * u)) as [CB|CC].
  + (* case B: u <= |w2| < 2u; every rounding is normal *)
    assert (Ed : d = RNX w2) by (destruct Rd as [E|[Hs _]]; [exact E|lra]).
    assert (Hd1 : u <= Rabs d) by (rewrite Ed; apply RNX_abs_ge; [apply fmtX_pow2|exact CBC]).
    assert (Hd2 : Rabs d <= 2 * u) by (rewrite Ed; apply RNX_abs_le; [rewrite <- U1; apply fmtX_pow2|lra]).
    assert (Et : tl = RNX (d / my)).
    { destruct Rt as [E|[Hs _]]; [exact E|].
      rewrite Rabs_div in Hs by exact Hmy0.
      assert (u / 2 <= Rabs d / Rabs my).
      { apply Rmult_le_reg_r with (Rabs my); [exact Hmy|]. rewrite div_mul_r by lra. clear - Hd1 Hy Hu0. nra. }
      lra. }
    assert (He2 : Rabs e2 <= u * u).
    { unfold e2. rewrite Ed. replace (u * u) with (pow2 (-52 - 54)) by (rewrite <- U2; reflexivity).
      apply RNX_err_pow. rewrite U1. lra. }
    assert (He3 : Rabs my * Rabs e3 <= u * Rabs d) by exact (He3rel Et).
    destruct (Rle_or_lt 1 (Rabs mx)) as [Mx1|Mx1].
    * apply (Hgoal (3 * (u * u))); [clear - He3 Hd2 He2 Hu0; nra|clear - Mx1 Huu; nra].
    * (* |mx| < 1: then |m| = 1, |x_l| <= u/2, |q| <= 1 *)
      assert (Hm1 : Rabs m < 1 + 4 * u) by lra.
      assert (Hmg : Rabs m = 1 \/ Rabs m = 1 + 2 * u) by (apply grid_near_1; [exact Fm|fold u; lra]).
      assert (Hm' : Rabs m = 1) by (destruct Hmg as [E|E]; [exact E|lra]).
      assert (Hml2 : Rabs ml <= u / 2).
      { unfold ml, m. rewrite <- Rabs_Ropp, Ropp_minus_distr, <- U54.
        replace (-54)%Z with (0 - 54)%Z by reflexivity. apply RNX_err_pow. rewrite pow2_0. lra. }
      assert (Hq1 : Rabs q <= 1) by (clear - Hqa Hm' Hy; nra).
      assert (Hw1' : Rabs w1 <= Rabs my * (u / 2)) by (rewrite Hw1; apply Rmult_le_compat_l; [lra|exact (Hth1 Hq1)]).
      assert (HW : Rabs w2 <= 3 * u / 2) by (rewrite Hw2; pose proof (Rabs_triang w1 ml) as T; clear - T Hw1' Hml2 Hy Hu0; nra).
      assert (Hd3 : Rabs d <= 3 * u / 2 + u * (3 * u / 2)).
      { rewrite Ed. pose proof (RNX_rel w2) as T1. fold u in T1. pose proof (Rabs_triang_inv (RNX w2) w2) as T2.
        clear - T1 T2 HW Hu0. nra. }
      apply (Hgoal (u * u + u * (3 * u / 2 + u * (3 * u / 2)))); [clear - He3 Hd3 He2 Hu0; nra|].
      assert (Hmx : 1 - u / 2 <= Rabs mx) by (replace mx with (m + ml) by (unfold ml; ring); pose proof (Rabs_triang_inv m (- ml)); rewrite Rabs_Ropp in H; replace (m - - ml) with (m + ml) in H by ring; lra).
      clear - Hmx Hu0 Hu. nra.
  + (* case C: |w2| >= 2u *)
    assert (Ed : d = RNX w2) by (destruct Rd as [E|[Hs _]]; [exact E|lra]).
    assert (Hd1 : 2 * u <= Rabs d) by (rewrite Ed; apply RNX_abs_ge; [rewrite <- U1; apply fmtX_pow2|exact CC]).
    assert (Et : tl = RNX (d / my)).
    { destruct Rt as [E|[Hs _]]; [exact E|].
      rewrite Rabs_div in Hs by exact Hmy0.
      assert (u <= Rabs d / Rabs my).
      { apply Rmult_le_reg_r with (Rabs my); [exact Hmy|]. rewrite div_mul_r by lra. clear - Hd1 Hy Hu0. nra. }
      lra. }
    assert (HW4 : Rabs w2 <= 4 * u) by (rewrite Hw2; pose proof (Rabs_triang w1 ml); lra).
    assert (He2 : Rabs e2 <= 2 * (u * u)).
    { unfold e2. rewrite Ed, <- U105. replace (-105)%Z with (-51 - 54)%Z by reflexivity.
      apply RNX_err_pow. rewrite U51. lra. }
    (* |w1| >= u, hence |q| >= 1 and |my| <= |m| *)
    assert (Hw1lo : u <= Rabs w1) by (rewrite Hw2 in CC; pose proof (Rabs_triang w1 ml); lra).
    assert (Hq1 : 1 <= Rabs q).
    { destruct (Rlt_or_le (Rabs q) 1) as [H|H]; [|exact H].
      assert (H0 : Rabs w1 <= Rabs my * (u / 2)) by (rewrite Hw1; apply Rmult_le_compat_l; [lra|apply Hth1; lra]).
      clear - H0 Hw1lo Hy Hu0. nra. }
    assert (Hmym : Rabs my <= Rabs m) by (clear - Hqa Hq1 Hy; nra).
    assert (Hw1q : Rabs w1 <= Rabs my * u) by (rewrite Hw1; apply Rmult_le_compat_l; lra).
    destruct (Rle_or_lt (1 + 4 * u) (Rabs my)) as [My|My].
    * (* |my| >= 1 + 4u: |d / my| <= 2u *)
      assert (Hdw : Rabs d <= Rabs w2 * (1 + u)).
      { rewrite Ed. pose proof (RNX_rel w2) as T1. fold u in T1. pose proof (Rabs_triang_inv (RNX w2) w2) as T2.
        clear - T1 T2 Hu0. nra. }
      assert (HWm : Rabs w2 <= u * (Rabs my + 1)) by (rewrite Hw2; pose proof (Rabs_triang w1 ml); lra).
      assert (Hdy : Rabs (d / my) <= 2 * u).
      { rewrite Rabs_div by exact Hmy0.
        apply Rmult_le_reg_r with (Rabs my); [exact Hmy|]. rewrite div_mul_r by lra.
        assert (A : Rabs d <= u * (Rabs my + 1) * (1 + u))
          by (apply Rle_trans with (Rabs w2 * (1 + u)); [exact Hdw|apply Rmult_le_compat_r; lra]).
        assert (B : (Rabs my + 1) * (1 + u) <= 2 * Rabs my) by (clear - My Hu0 Hu; nra).
        assert (C : u * ((Rabs my + 1) * (1 + u)) <= u * (2 * Rabs my)) by (apply Rmult_le_compat_l; lra).
        lra. }
      assert (He3 : Rabs e3 <= u * u).
      { unfold e3. rewrite Et. replace (u * u) with (pow2 (-52 - 54)) by (rewrite <- U2; reflexivity).
        apply RNX_err_pow. rewrite U1. exact Hdy. }
      apply (Hgoal (u * u * Rabs m + 2 * (u * u))); [clear - He3 Hmym He2 Huu Hy; nra|clear - Hmxlo Hmym My Huu Hu0 Hu; nra].
    * (* |my| in {1, 1 + 2u} *)
      assert (Hg : Rabs my = 1 \/ Rabs my = 1 + 2 * u) by (apply grid_near_1; [exact Fy|fold u; lra]).
      destruct Hg as [G1|G2].
      -- (* |my| = 1: t_h = q exactly, w1 = 0 *)
         exfalso.
         assert (Fq : fmtX q).
         { unfold q. destruct (Rcase_abs my) as [Hn|Hp].
           - rewrite Rabs_left in G1 by exact Hn. replace my with (-1) by lra.
             replace (m / -1) with (- m) by field. apply generic_format_opp. exact Fm.
           - rewrite Rabs_right in G1 by exact Hp. rewrite G1.
             replace (m / 1) with m by field. exact Fm. }
         assert (th = q) by (apply round_generic; [apply valid_rnd_N|exact Fq]).
         assert (Rabs w1 = 0) by (rewrite Hw1; replace (th - q) with 0 by lra; rewrite Rabs_R0; ring).
         lra.
      -- (* |my| = 1 + 2u: |d| <= 2u + 4u², so |d / my| <= 2u *)
         assert (HW : Rabs w2 <= 2 * u + 4 * (u * u)).
         { rewrite Hw2. pose proof (Rabs_triang w1 ml) as T. rewrite G2 in Hw1q. clear - T Hw1q Hml Huu Hu0. nra. }
         assert (Fb : fmtX (2 * u + 4 * (u * u))).
         { assert (E1 : pow2 (-104) = 4 * (u * u))
             by (unfold u; replace 4 with (pow2 2) by reflexivity; rewrite <- !pow2_plus; reflexivity).
           assert (E2 : IZR 4503599627370497 = pow2 52 + 1)
             by (replace (pow2 52) with (IZR 4503599627370496) by reflexivity; rewrite <- plus_IZR; reflexivity).
           replace (2 * u + 4 * (u * u)) with (IZR 4503599627370497 * pow2 (-104)).
           - apply fmtX_int. lia.
           - rewrite E2, Rmult_plus_distr_r, <- pow2_plus, Rmult_1_l, E1.
             replace (52 + -104)%Z with (-52)%Z by reflexivity. rewrite U1. ring. }
         assert (Hd : Rabs d <= 2 * u + 4 * (u * u)) by (rewrite Ed; apply RNX_abs_le; assumption).
         assert (Hdy : Rabs (d / my) <= 2 * u).
         { rewrite Rabs_div, G2 by exact Hmy0.
           apply Rmult_le_reg_r with (1 + 2 * u); [lra|]. rewrite div_mul_r by lra. lra. }
         assert (He3 : Rabs e3 <= u * u).
         { unfold e3. rewrite Et. replace (u * u) with (pow2 (-52 - 54)) by (rewrite <- U2; reflexivity).
           apply RNX_err_pow. rewrite U1. exact Hdy. }
         assert (Hmx : 1 + u <= Rabs mx) by lra.
         apply (Hgoal ((1 + 2 * u) * (u * u) + 2 * (u * u))); [rewrite G2; clear - He3 He2 Huu Hu0; nra|clear - Hmx Huu Hu0; nra].
Qed.

(** ** From the scaled core to binary64 *)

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

(** Algorithm D1 as written in [src/dd.rs]. *)
Definition d1_steps (xh xl y : R) :=
  let th := RN (xh / y) in
  let pih := RN (th * y) in
  let pil := RN (th * y - pih) in
  let dh := RN (xh - pih) in
  let dt := RN (dh - pil) in
  let d := RN (dt + xl) in
  let tl := RN (d / y) in
  let zh := RN (th + tl) in
  let w := RN (zh - th) in
  let zl := RN (tl - w) in
  (th, pih, pil, dh, dt, d, tl, zh, w, zl).

Section Binary64.

Variables xh xl y : R.
Hypothesis Fxh : fmt xh.
Hypothesis Fy : fmt y.
Hypothesis Nrm : xh = RN (xh + xl).
Hypothesis Rngx : pow2 (-480) <= Rabs xh <= pow2 480.
Hypothesis Rngy : pow2 (-480) <= Rabs y <= pow2 480.

Lemma D1_main :
  let th := RN (xh / y) in
  let pih := RN (th * y) in
  let pil := RN (th * y - pih) in
  let dh := RN (xh - pih) in
  let dt := RN (dh - pil) in
  let d := RN (dt + xl) in
  let tl := RN (d / y) in
  let zh := RN (th + tl) in
  let w := RN (zh - th) in
  let zl := RN (tl - w) in
  Rabs (zh + zl - (xh + xl) / y) <= D1_K * pow2 (-106) * Rabs ((xh + xl) / y) /\
  pil = th * y - pih /\ dh = xh - pih /\ dt = dh - pil /\
  zh + zl = th + tl /\ zh = RN (zh + zl) /\
  Rabs th <= pow2 965 /\ Rabs tl <= pow2 965 /\ Rabs zh <= pow2 965 /\
  Rabs w <= pow2 965 /\ Rabs zl <= pow2 965 /\ Rabs pih <= pow2 965 /\
  Rabs pil <= pow2 965 /\ Rabs dh <= pow2 965 /\ Rabs dt <= pow2 965 /\ Rabs d <= pow2 965.
Proof.
intros th pih pil dh dt d tl zh w zl.
set (u := pow2 (-53)).
assert (Hu0 : 0 < u) by apply pow2_pos.
assert (Hu : 1024 * u <= 1).
{ unfold u. replace 1024 with (pow2 10) by reflexivity. rewrite <- pow2_plus, <- pow2_0. apply pow2_le. lia. }
(* the two scales *)
destruct (scale_operand xh xl Nrm Rngx) as [Hk1 [Hxhm [Hx Hm]]].
set (k1 := (mag radix2 xh - 1)%Z) in *.
set (mx := (xh + xl) * pow2 (- k1)) in *.
set (m := RNX mx) in *.
assert (Ny : y = RN (y + 0)) by (rewrite Rplus_0_r; symmetry; apply round_generic; [apply valid_rnd_N|exact Fy]).
destruct (scale_operand y 0 Ny Rngy) as [Hk2 [Hym [_ Hmy]]].
set (k2 := (mag radix2 y - 1)%Z) in *.
set (Y := RNX ((y + 0) * pow2 (- k2))) in *.
(* strict upper bounds: |m|, |Y| < 2 *)
assert (Hm2 : Rabs m < 2).
{ assert (H : Rabs xh < pow2 (k1 + 1)).
  { unfold k1. replace (mag radix2 xh - 1 + 1)%Z with (mag radix2 xh : Z) by ring. apply bpow_mag_gt. }
  rewrite Hxhm, Rabs_mult, (Rabs_pos_eq (pow2 k1)), pow2_plus, pow2_1 in H by (apply Rlt_le, pow2_pos).
  pose proof (pow2_pos k1) as P. clear - H P. nra. }
assert (HY2 : Rabs Y < 2).
{ assert (H : Rabs y < pow2 (k2 + 1)).
  { unfold k2. replace (mag radix2 y - 1 + 1)%Z with (mag radix2 y : Z) by ring. apply bpow_mag_gt. }
  rewrite Hym, Rabs_mult, (Rabs_pos_eq (pow2 k2)), pow2_plus, pow2_1 in H by (apply Rlt_le, pow2_pos).
  pose proof (pow2_pos k2) as P. clear - H P. nra. }
assert (FY : fmtX Y) by apply fmtX_RNX.
assert (Fm : fmtX m) by apply fmtX_RNX.
assert (HY0 : Y <> 0) by (intro H; rewrite H, Rabs_R0 in Hmy; lra).
set (s := pow2 k1). set (t := pow2 k2).
set (j := (k1 - k2)%Z). set (S := pow2 j).
assert (Hs0 : 0 < s) by apply pow2_pos. assert (Ht0 : 0 < t) by apply pow2_pos.
assert (HS0 : 0 < S) by apply pow2_pos.
assert (HSt : S * t = s) by (unfold S, t, s, j; rewrite <- pow2_plus; f_equal; ring).
assert (Hj1 : (-960 <= j)%Z) by (unfold j; lia).
assert (Hj2 : (j <= 960)%Z) by (unfold j; lia).
assert (Hk1' : (-480 <= k1)%Z) by lia.
(* step 1: t_h = S ths *)
set (ths := RNX (m / Y)).
assert (Hq : xh / y = S * (m / Y)).
{ rewrite Hxhm, Hym. fold s t. rewrite <- HSt. field. split; [exact HY0|lra]. }
assert (Hth : th = S * ths).
{ unfold th. rewrite Hq. unfold ths.
  destruct (RN_scaled j (m / Y) Hj1) as [E|[Hs _]]; [exact E|].
  exfalso. rewrite Rabs_div in Hs by exact HY0.
  assert (/ 2 <= Rabs m / Rabs Y) by (apply Rmult_le_reg_r with (Rabs Y); [lra|]; rewrite div_mul_r by lra; lra).
  assert (pow2 (-62) < / 2) by (replace (/ 2) with (pow2 (-1)) by reflexivity; apply bpow_lt; lia).
  lra. }
assert (Hthr : / 2 <= Rabs ths <= 2).
{ split.
  - apply RNX_abs_ge; [replace (/ 2) with (pow2 (-1)) by reflexivity; apply fmtX_pow2|].
    rewrite Rabs_div by exact HY0.
    apply Rmult_le_reg_r with (Rabs Y); [lra|]. rewrite div_mul_r by lra. lra.
  - apply RNX_abs_le; [replace 2 with (pow2 1) by reflexivity; apply fmtX_pow2|].
    rewrite Rabs_div by exact HY0.
    apply Rmult_le_reg_r with (Rabs Y); [lra|]. rewrite div_mul_r by lra. lra. }
(* pih = s pis, a normal number *)
assert (Hty : th * y = s * (ths * Y)) by (rewrite Hth, Hym; fold t; rewrite <- HSt; ring).
set (pis := RNX (ths * Y)).
assert (Hpih : pih = s * pis).
{ unfold pih. rewrite Hty. unfold pis, s.
  destruct (RN_scaled k1 (ths * Y) ltac:(lia)) as [E|[Hs _]]; [exact E|].
  exfalso. rewrite Rabs_mult in Hs.
  assert (P62 : pow2 (-62) < / 2) by (replace (/ 2) with (pow2 (-1)) by reflexivity; apply bpow_lt; lia).
  clear - Hs Hthr Hmy P62. nra. }
(* pil is exact (2Prod) *)
assert (Fth : fmt th) by apply fmt_RN.
assert (Hpil : pil = th * y - pih).
{ unfold pil. apply round_generic; [apply valid_rnd_N|].
  replace (th * y - pih) with (- (RN (th * y) - th * y)) by (unfold pih; ring).
  apply generic_format_opp.
  apply (mult_error_FLT radix2 (-1074) 53 ZnearestE th y Fth Fy).
  intros _. rewrite Hty, Rabs_mult, (Rabs_pos_eq s) by lra.
  assert (pow2 (-1074 + 2 * 53 - 1) <= pow2 (-481)) by (apply pow2_le; lia).
  assert (pow2 (-480) <= s) by (apply pow2_le; lia).
  assert (Hp : pow2 (-481) = pow2 (-480) / 2)
    by (replace (-481)%Z with (-480 + -1)%Z by reflexivity; rewrite pow2_plus; reflexivity).
  rewrite Rabs_mult.
  assert (H2 : / 2 <= Rabs ths * Rabs Y) by (clear - Hthr Hmy; nra).
  assert (H3 : pow2 (-480) * / 2 <= s * (Rabs ths * Rabs Y))
    by (apply Rmult_le_compat; [apply Rlt_le, pow2_pos|lra|lra|exact H2]).
  lra. }
(* dh is exact (Sterbenz) *)
assert (Hpis : Rabs (pis - m) <= 3 * u * Rabs m).
{ assert (H1 : Rabs (ths - m / Y) <= u * Rabs (m / Y)) by apply RNX_rel.
  assert (H2 : Rabs (pis - ths * Y) <= u * Rabs (ths * Y)) by apply RNX_rel.
  rewrite Rabs_div in H1 by exact HY0.
  assert (H1' : Rabs (ths * Y - m) <= u * Rabs m).
  { replace (ths * Y - m) with ((ths - m / Y) * Y) by (field; exact HY0).
    rewrite Rabs_mult. apply Rmult_le_reg_r with (/ Rabs Y); [apply Rinv_0_lt_compat; lra|].
    rewrite Rmult_assoc, Rinv_r, Rmult_1_r by lra. unfold Rdiv in H1. lra. }
  assert (H3 : Rabs (ths * Y) <= (1 + u) * Rabs m) by (pose proof (Rabs_triang_inv (ths * Y) m); lra).
  replace (pis - m) with ((pis - ths * Y) + (ths * Y - m)) by ring.
  apply Rle_trans with (Rabs (pis - ths * Y) + Rabs (ths * Y - m)); [apply Rabs_triang|].
  assert (A : u * Rabs (ths * Y) <= u * ((1 + u) * Rabs m)) by (apply Rmult_le_compat_l; lra).
  assert (B : u * u * Rabs m <= u * Rabs m).
  { pose proof (Rabs_pos m) as P. apply Rmult_le_compat_r; [exact P|]. clear - Hu0 Hu. nra. }
  lra. }
assert (Hdh : dh = xh - pih).
{ unfold dh. apply round_generic; [apply valid_rnd_N|].
  apply sterbenz_near; [exact Fxh|apply fmt_RN|].
  fold pih. rewrite Hxhm, Hpih. fold s.
  replace (s * m - s * pis) with (- (s * (pis - m))) by ring.
  rewrite Rabs_Ropp, !Rabs_mult, (Rabs_pos_eq s) by lra.
  assert (Hmp : Rabs m - Rabs (m - pis) <= Rabs pis).
  { pose proof (Rabs_triang_inv m (m - pis)) as H. replace (m - (m - pis)) with pis in H by ring. exact H. }
  rewrite Rabs_minus_sym in Hmp.
  assert (A1 : Rabs m - 3 * u * Rabs m <= Rabs pis) by lra.
  assert (A2 : 0 <= Rabs m) by apply Rabs_pos.
  assert (Hh : Rabs (pis - m) <= Rabs pis / 2) by (clear - Hpis A1 A2 Hu0 Hu; nra).
  apply Rle_trans with (s * (Rabs pis / 2)); [apply Rmult_le_compat_l; lra|right; field]. }
(* dt is exact: the remainder of the division *)
set (w1 := m - ths * Y).
assert (Hv : dh - pil = s * w1).
{ rewrite Hdh, Hpil, Hxhm, Hty. unfold w1. fold s. ring. }
assert (Fw1 : fmtX w1).
{ unfold w1, ths. apply div_error_FLX; [exact prec_gt_0_53|apply valid_rnd_N|exact Fm|exact FY]. }
assert (Hdt : dt = dh - pil).
{ unfold dt. apply round_generic; [apply valid_rnd_N|].
  destruct (Rle_or_lt (pow2 (-1022)) (Rabs (dh - pil))) as [Hn|Hsm].
  - apply generic_format_FLT_FLX; [exact Hn|].
    rewrite Hv. unfold s. replace (pow2 k1 * w1) with (w1 * pow2 k1) by ring.
    apply mult_bpow_exact_FLX; exact Fw1.
  - apply fmt_sub_small; [apply fmt_RN|apply fmt_RN|].
    apply Rlt_le, Rlt_le_trans with (pow2 (-1022)); [exact Hsm|apply pow2_le; lia]. }
(* steps 2 and 3, scaled: ds = d / s, tls = tl / S *)
set (ml := mx - m).
assert (Hxl : xl = s * ml).
{ unfold ml. replace xl with ((xh + xl) - xh) by ring. rewrite Hx, Hxhm. fold s. ring. }
set (w2 := w1 + ml).
assert (Hdarg : dt + xl = s * w2) by (rewrite Hdt, Hv, Hxl; unfold w2; ring).
set (ds := d * pow2 (- k1)).
assert (Hds : d = s * ds).
{ unfold ds, s. transitivity ((pow2 k1 * pow2 (- k1)) * d); [|ring].
  rewrite <- pow2_plus. replace (k1 + - k1)%Z with 0%Z by ring. rewrite pow2_0. ring. }
assert (Rd : ds = RNX w2 \/ (Rabs w2 <= pow2 (-62) /\ Rabs (ds - w2) <= pow2 (-115))).
{ unfold ds, d. rewrite Hdarg. unfold s.
  destruct (RN_scaled k1 w2 ltac:(lia)) as [E|E]; [left|right; exact E].
  rewrite E. transitivity ((pow2 k1 * pow2 (- k1)) * RNX w2); [ring|].
  rewrite <- pow2_plus. replace (k1 + - k1)%Z with 0%Z by ring. rewrite pow2_0. ring. }
assert (Htarg : d / y = S * (ds / Y)).
{ rewrite Hds, Hym. fold t. rewrite <- HSt. field. split; [exact HY0|lra]. }
set (tls := tl * pow2 (- j)).
assert (Htl : tl = S * tls).
{ unfold tls, S. transitivity ((pow2 j * pow2 (- j)) * tl); [|ring].
  rewrite <- pow2_plus. replace (j + - j)%Z with 0%Z by ring. rewrite pow2_0. ring. }
assert (Rt : tls = RNX (ds / Y) \/ (Rabs (ds / Y) <= pow2 (-61) /\ Rabs (tls - ds / Y) <= pow2 (-115))).
{ unfold tls, tl. rewrite Htarg. unfold S.
  destruct (RN_scaled j (ds / Y) Hj1) as [E|[E1 E2]].
  - left. rewrite E. transitivity ((pow2 j * pow2 (- j)) * RNX (ds / Y)); [ring|].
    rewrite <- pow2_plus. replace (j + - j)%Z with 0%Z by ring. rewrite pow2_0. ring.
  - right. split; [|exact E2].
    apply Rle_trans with (pow2 (-62)); [exact E1|apply pow2_le; lia]. }
(* the core *)
destruct (d1_core mx Y ds tls (conj (proj1 Hm) Hm2) FY (conj (proj1 Hmy) HY2) Rd Rt)
  as [Hrel [Hthr' Htls]].
fold m ths in Hrel.
(* the Fast2Sum is exact *)
assert (Htlth : Rabs tl <= Rabs th).
{ rewrite Htl, Hth, !Rabs_mult, (Rabs_pos_eq S) by lra.
  assert (pow2 (-50) <= / 2) by (replace (/ 2) with (pow2 (-1)) by reflexivity; apply pow2_le; lia).
  apply Rmult_le_compat_l; lra. }
assert (Hfs : zh + zl = th + tl).
{ unfold zl, w, zh.
  replace (RN (th + tl) - th) with (- (th - RN (th + tl))) by ring.
  rewrite round_NE_opp.
  replace (tl - - RN (th - RN (th + tl))) with (tl + RN (th - RN (th + tl))) by ring.
  exact (Fast2Sum_correct (-1074) 53 (fun z => negb (Z.even z)) eq_refl
           ltac:(lia) choice_NE_sym th tl (fmt_RN _) (fmt_RN _) Htlth). }
(* magnitudes *)
assert (HSle : S <= pow2 960) by (apply pow2_le; exact Hj2).
assert (Hsle : s <= pow2 480) by (apply pow2_le; lia).
assert (P : forall e, (965 <= e)%Z -> pow2 965 <= pow2 e) by (intros e He; apply pow2_le; exact He).
assert (P961 : pow2 961 = 2 * pow2 960) by (replace 2 with (pow2 1) by reflexivity; rewrite <- pow2_plus; reflexivity).
assert (P962 : pow2 962 = 4 * pow2 960) by (replace 4 with (pow2 2) by reflexivity; rewrite <- pow2_plus; reflexivity).
assert (P965 : pow2 965 = 32 * pow2 960) by (replace 32 with (pow2 5) by reflexivity; rewrite <- pow2_plus; reflexivity).
assert (P480 : pow2 480 <= pow2 960) by (apply pow2_le; lia).
pose proof (pow2_pos 960) as P0.
assert (Bth : Rabs th <= 2 * pow2 960) by (rewrite Hth, Rabs_mult, (Rabs_pos_eq S) by lra; clear - Hthr HSle HS0; nra).
assert (Btl : Rabs tl <= pow2 960).
{ rewrite Htl, Rabs_mult, (Rabs_pos_eq S) by lra.
  assert (H50 : pow2 (-50) <= 1) by (rewrite <- pow2_0; apply pow2_le; lia).
  pose proof (Rabs_pos tls) as Ptl. clear - Htls H50 HSle HS0 Ptl. nra. }
assert (Bzh : Rabs zh <= pow2 962).
{ apply RN_abs_le; [lia|]. rewrite P962.
  apply Rle_trans with (Rabs th + Rabs tl); [apply Rabs_triang|lra]. }
assert (P963 : pow2 963 = 8 * pow2 960) by (replace 8 with (pow2 3) by reflexivity; rewrite <- pow2_plus; reflexivity).
assert (Bw : Rabs w <= pow2 963).
{ apply RN_abs_le; [lia|]. rewrite P963. rewrite P962 in Bzh.
  unfold Rminus. apply Rle_trans with (Rabs zh + Rabs (- th)); [apply Rabs_triang|].
  rewrite Rabs_Ropp. lra. }
assert (Bzl : Rabs zl <= pow2 965).
{ apply RN_abs_le; [lia|]. rewrite P965.
  unfold Rminus. apply Rle_trans with (Rabs tl + Rabs (- w)); [apply Rabs_triang|].
  rewrite Rabs_Ropp. rewrite P963 in Bw. lra. }
assert (Bty : Rabs (th * y) <= 4 * pow2 960).
{ rewrite Hty, Rabs_mult, (Rabs_pos_eq s), Rabs_mult by lra.
  assert (Rabs ths * Rabs Y <= 4) by (clear - Hthr HY2 Hmy; nra).
  apply Rle_trans with (pow2 960 * 4); [apply Rmult_le_compat; try lra; apply Rmult_le_pos; apply Rabs_pos|lra]. }
assert (Bpih : Rabs pih <= 4 * pow2 960).
{ rewrite <- P962. apply RN_abs_le; [lia|]. rewrite P962. exact Bty. }
assert (Bxh : Rabs xh <= pow2 960) by lra.
assert (Bpil : Rabs pil <= 8 * pow2 960).
{ rewrite Hpil. unfold Rminus. apply Rle_trans with (Rabs (th * y) + Rabs (- pih)); [apply Rabs_triang|].
  rewrite Rabs_Ropp. lra. }
assert (Bdh : Rabs dh <= 5 * pow2 960).
{ rewrite Hdh. unfold Rminus. apply Rle_trans with (Rabs xh + Rabs (- pih)); [apply Rabs_triang|].
  rewrite Rabs_Ropp. lra. }
assert (Bdt : Rabs dt <= 13 * pow2 960).
{ rewrite Hdt. unfold Rminus. apply Rle_trans with (Rabs dh + Rabs (- pil)); [apply Rabs_triang|].
  rewrite Rabs_Ropp. lra. }
assert (Bxl : Rabs xl <= pow2 960).
{ rewrite Hxl, Rabs_mult, (Rabs_pos_eq s) by lra.
  assert (Rabs ml <= 1).
  { unfold ml, m. rewrite <- Rabs_Ropp, Ropp_minus_distr.
    apply Rle_trans with (pow2 (1 - 54)).
    - apply RNX_err_pow. replace (pow2 1) with 2 by reflexivity.
      destruct (Rle_or_lt (Rabs mx) 2) as [H|H]; [exact H|].
      assert (2 <= Rabs m) by (apply RNX_abs_ge; [replace 2 with (pow2 1) by reflexivity; apply fmtX_pow2|lra]).
      lra.
    - rewrite <- pow2_0. apply pow2_le. lia. }
  pose proof (Rabs_pos ml) as Pml. clear - H Pml Hsle Hs0 P480. nra. }
assert (Bd : Rabs d <= pow2 965).
{ apply RN_abs_le; [lia|]. rewrite P965.
  apply Rle_trans with (Rabs dt + Rabs xl); [apply Rabs_triang|lra]. }
repeat split.
- (* the relative error *)
  rewrite Hfs, Hth, Htl.
  replace ((xh + xl) / y) with (S * (mx / Y)).
  2:{ rewrite Hx, Hym. fold s t. rewrite <- HSt. field. split; [exact HY0|lra]. }
  replace (S * ths + S * tls - S * (mx / Y)) with (S * (ths + tls - mx / Y)) by ring.
  rewrite !(Rabs_mult S), (Rabs_pos_eq S) by lra.
  assert (0 <= Rabs (mx / Y)) by apply Rabs_pos.
  apply Rle_trans with (S * (D1_K * pow2 (-106) * Rabs (mx / Y))); [apply Rmult_le_compat_l; lra|right; ring].
- exact Hpil.
- exact Hdh.
- exact Hdt.
- exact Hfs.
- rewrite Hfs. reflexivity.
- rewrite P965. lra.
- rewrite P965. lra.
- apply Rle_trans with (pow2 962); [exact Bzh|apply pow2_le; lia].
- apply Rle_trans with (pow2 963); [exact Bw|apply pow2_le; lia].
- exact Bzl.
- rewrite P965. lra.
- rewrite P965. lra.
- rewrite P965. lra.
- rewrite P965. lra.
- exact Bd.
Qed.

End Binary64.

Theorem D1_binary64 : forall xh xl y,
  fmt xh -> fmt y -> xh = RN (xh + xl) ->
  pow2 (-480) <= Rabs xh <= pow2 480 -> pow2 (-480) <= Rabs y <= pow2 480 ->
  let '(th, pih, pil, dh, dt, d, tl, zh, w, zl) := d1_steps xh xl y in
  Rabs (zh + zl - (xh + xl) / y) <= D1_K * pow2 (-106) * Rabs ((xh + xl) / y) /\
  pil = th * y - pih /\ dh = xh - pih /\ dt = dh - pil /\
  zh + zl = th + tl /\ zh = RN (zh + zl) /\
  Rabs th <= pow2 965 /\ Rabs tl <= pow2 965 /\ Rabs zh <= pow2 965 /\
  Rabs w <= pow2 965 /\ Rabs zl <= pow2 965 /\ Rabs pih <= pow2 965 /\
  Rabs pil <= pow2 965 /\ Rabs dh <= pow2 965 /\ Rabs dt <= pow2 965 /\ Rabs d <= pow2 965.
Proof.
intros xh xl y Fxh Fy Nrm Rngx Rngy.
exact (D1_main xh xl y Fxh Fy Nrm Rngx Rngy).
Qed.

Print Assumptions D1_binary64.
