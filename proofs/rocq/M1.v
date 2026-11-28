(** * Algorithm M1 ([dd · f64], DWTimesFP3, Chapter 11.2) in binary64

    Statement ([M1_binary64] at the end). Let [x_h], [x_l], [y] be binary64
    numbers with [x_h = RN(x_h + x_l)] and [x_h], [y] in the safe range
    ([2^-480 <= |x_h|, |y| <= 2^480]). Let the steps of M1 be, as in
    [impl Mul<f64> for DoubleDouble] ([src/dd.rs]):

    1. [c_h = RN(x_h y)]; [c_l1 = RN(x_h y - c_h)] (the FMA of 2Prod);
    2. [c_l3 = RN(x_l y + c_l1)] (one FMA);
    3. [z_h = RN(c_h + c_l3)]; [w = RN(z_h - c_h)]; [z_l = RN(c_l3 - w)].

    Then [|z_h + z_l - x y| <= 2u² |x y|] with [x = x_h + x_l], [u = 2^-53]
    (the bound of [ERROR_BOUNDS]; [M1_K = 2]); [c_l1] and the Fast2Sum are
    exact, [z_h = RN(z_h + z_l)], and every rounded intermediate result is at
    most [2^965] in magnitude.

    Method. Scaled to [1 <= |m| < 2], [1 <= |y| <= 2] (with the scales of
    [Lemmas.scale_operand]), the error is the rounding error [e] of step 2,
    of [v = c_l1 + x_l y], and [P = |m y|] lies in [[1, 4)]. If [P >= 2],
    [|v| <= 4u] gives [|e| <= 2u²] and [|x y| >= 1]. If [P < 2] and
    [|v| <= 2u], [|e| <= u²]. If [P < 2] and [|v| > 2u], [|e| <= 2u²], which
    suffices when [|x y| >= 1]; otherwise [P < 1 / (1 - u)], and then [v]
    lies within [u (P - 1) < u² P] of the binary64 number [2u], so that
    [|e| <= u² P <= 2u² |x y|]. (Gappa 1.8.3 reached only [2u² (1 + 2^-37)]
    here; this proof is in Rocq + Flocq.) The rounding of step 2 may
    underflow in the safe range; the scaled core accepts "rounding to 53
    bits, or an absolute error at most [2^-115] of a value at most
    [2^-62]", and the binary64 theorem derives that. *)

From Stdlib Require Import Reals Psatz ZArith.
From Flocq Require Import Core Mult_error Pff2Flocq.
From XP Require Import Model M3 Lemmas.

Open Scope R_scope.

Definition m1_steps (xh xl y : R) :=
  let ch := RN (xh * y) in
  let cl1 := RN (xh * y - ch) in
  let c := RN (xl * y + cl1) in
  let zh := RN (ch + c) in
  let w := RN (zh - ch) in
  let zl := RN (c - w) in
  (ch, cl1, c, zh, w, zl).

(** The constant of the bound, in units of [u² = 2^-106]. *)
Definition M1_K := 2.
Definition K1 := M1_K * pow2 (-106).

(** Rounding to nearest is at least as close as any number of the format. *)
Lemma RNX_nearest : forall g z, fmtX g -> Rabs (RNX z - z) <= Rabs (g - z).
Proof.
intros g z Fg.
destruct (round_N_pt radix2 (FLX_exp 53) (fun k => negb (Z.even k)) z) as [_ H].
apply H. exact Fg.
Qed.

(** ** The scaled core *)

Lemma m1_core : forall mx my c,
  1 <= Rabs (RNX mx) < 2 -> 1 <= Rabs (RNX my) <= 2 ->
  let m := RNX mx in
  let Y := RNX my in
  let ch := RNX (m * Y) in
  let v := (m * Y - ch) + (mx - m) * Y in
  (c = RNX v \/ (Rabs v <= pow2 (-62) /\ Rabs (c - v) <= pow2 (-115))) ->
  Rabs (ch + c - mx * Y) <= K1 * Rabs (mx * Y) /\ Rabs c <= pow2 (-50).
Proof.
intros mx my c Hm HY m Y ch v Rc.
fold m in Hm. fold Y in HY.
set (u := pow2 (-53)).
assert (Hu0 : 0 < u) by apply pow2_pos.
assert (Hu : 1024 * u <= 1).
{ unfold u. replace 1024 with (pow2 10) by reflexivity. rewrite <- pow2_plus, <- pow2_0. apply pow2_le. lia. }
assert (U2 : pow2 (-106) = u * u) by (unfold u; rewrite <- pow2_plus; reflexivity).
assert (U1 : pow2 (-52) = 2 * u) by (unfold u; replace 2 with (pow2 1) at 1 by reflexivity; rewrite <- pow2_plus; reflexivity).
assert (U51 : pow2 (-51) = 4 * u) by (unfold u; replace 4 with (pow2 2) by reflexivity; rewrite <- pow2_plus; reflexivity).
assert (U50 : pow2 (-50) = 8 * u) by (unfold u; replace 8 with (pow2 3) by reflexivity; rewrite <- pow2_plus; reflexivity).
assert (U105 : pow2 (-105) = 2 * (u * u)) by (unfold u; replace 2 with (pow2 1) at 1 by reflexivity; rewrite <- !pow2_plus; reflexivity).
assert (Huu : 0 < u * u) by (apply Rmult_lt_0_compat; lra).
assert (Huu1 : u * u <= u / 1024) by (clear - Hu0 Hu; nra).
assert (U115 : pow2 (-115) <= u * u / 256).
{ replace (u * u / 256) with (pow2 (-114)).
  - apply pow2_le. lia.
  - unfold u. replace (-114)%Z with (-8 + (-53 + -53))%Z by reflexivity. rewrite !pow2_plus.
    replace (pow2 (-8)) with (/ 256) by reflexivity. field. }
assert (U62 : pow2 (-62) <= u) by (apply pow2_le; lia).
assert (HK : 2 <= M1_K) by (unfold M1_K; lra).
(* the quantities *)
set (p := m * Y).
assert (HP : Rabs p = Rabs m * Rabs Y) by (unfold p; apply Rabs_mult).
assert (HP1 : 1 <= Rabs p) by (rewrite HP; clear - Hm HY; nra).
assert (HP4 : Rabs p < 4) by (rewrite HP; clear - Hm HY; nra).
assert (HYP : Rabs Y <= Rabs p) by (rewrite HP; clear - Hm HY; nra).
set (cl1 := p - ch).
set (ml := mx - m).
assert (Hmx2 : Rabs mx <= 2).
{ destruct (Rle_or_lt (Rabs mx) 2) as [H|H]; [exact H|].
  assert (2 <= Rabs m) by (apply RNX_abs_ge; [replace 2 with (pow2 1) by reflexivity; apply fmtX_pow2|lra]).
  lra. }
assert (Hml : Rabs ml <= u).
{ unfold ml, m. rewrite <- Rabs_Ropp, Ropp_minus_distr.
  replace u with (pow2 (1 - 54)) by reflexivity. apply RNX_err_pow.
  replace (pow2 1) with 2 by reflexivity. exact Hmx2. }
assert (HmlY : Rabs (ml * Y) <= u * Rabs p).
{ rewrite Rabs_mult. pose proof (Rabs_pos ml). pose proof (Rabs_pos Y).
  apply Rle_trans with (u * Rabs Y); [apply Rmult_le_compat_r; lra|]. apply Rmult_le_compat_l; lra. }
assert (Hcl4 : Rabs cl1 <= 2 * u).
{ unfold cl1, ch. rewrite <- Rabs_Ropp, Ropp_minus_distr, <- U1.
  replace (-52)%Z with (2 - 54)%Z by reflexivity. apply RNX_err_pow.
  replace (pow2 2) with 4 by reflexivity. lra. }
assert (Hcl2 : Rabs p <= 2 -> Rabs cl1 <= u).
{ intros H. unfold cl1, ch. rewrite <- Rabs_Ropp, Ropp_minus_distr.
  replace u with (pow2 (1 - 54)) by reflexivity. apply RNX_err_pow.
  replace (pow2 1) with 2 by reflexivity. exact H. }
assert (Hv : v = cl1 + ml * Y) by reflexivity.
assert (HW : Rabs v <= Rabs cl1 + u * Rabs p).
{ rewrite Hv. pose proof (Rabs_triang cl1 (ml * Y)). lra. }
assert (HW2 : Rabs v <= Rabs cl1 + 2 * u).
{ rewrite Hv. pose proof (Rabs_triang cl1 (ml * Y)) as T. rewrite Rabs_mult in T.
  assert (Rabs ml * Rabs Y <= u * 2) by (apply Rmult_le_compat; try apply Rabs_pos; lra). lra. }
(* the error is the rounding error of step 2 *)
assert (HE : ch + c - mx * Y = c - v) by (unfold v, ml; ring).
assert (HmxY : Rabs (mx * Y) >= Rabs p * (1 - u)).
{ replace (mx * Y) with (p + ml * Y) by (unfold p, ml; ring).
  pose proof (Rabs_triang_inv p (- (ml * Y))) as T. rewrite Rabs_Ropp in T.
  replace (p - - (ml * Y)) with (p + ml * Y) in T by ring. lra. }
assert (Hgoal : Rabs (c - v) <= 2 * (u * u) * (Rabs p * (1 - u)) ->
                Rabs (ch + c - mx * Y) <= K1 * Rabs (mx * Y)).
{ intros H. rewrite HE. unfold K1. rewrite U2.
  apply Rle_trans with (2 * (u * u) * (Rabs p * (1 - u))); [exact H|].
  assert (0 <= Rabs p * (1 - u)) by (clear - HP1 Hu; nra).
  apply Rmult_le_compat; try lra. apply Rmult_le_compat_r; lra. }
assert (Hlow : 1 - u <= Rabs p * (1 - u)) by (clear - HP1 Hu Hu0; nra).
split.
- destruct Rc as [Ec|[Vs Cs]].
  2:{ (* underflow: slack *) apply Hgoal.
       assert (A : 2 * (u * u) * (1 - u) <= 2 * (u * u) * (Rabs p * (1 - u))) by (apply Rmult_le_compat_l; lra).
       assert (B : u * u / 256 <= 2 * (u * u) * (1 - u)) by (clear - Hu Hu0 Huu; nra).
       lra. }
  destruct (Rle_or_lt 2 (Rabs p)) as [P2|P2].
  + (* (a) P >= 2 *)
    assert (Hev : Rabs (c - v) <= 2 * (u * u)).
    { rewrite Ec, <- U105. replace (-105)%Z with (-51 - 54)%Z by reflexivity.
      apply RNX_err_pow. rewrite U51. lra. }
    apply Hgoal. assert (1 <= Rabs p * (1 - u)) by (clear - P2 Hu Hu0; nra). nra.
  + assert (Hcl : Rabs cl1 <= u) by (apply Hcl2; lra).
    destruct (Rle_or_lt (Rabs v) (2 * u)) as [W2|W2].
    * (* (b) |v| <= 2u *)
      assert (Hev : Rabs (c - v) <= u * u).
      { rewrite Ec. replace (u * u) with (pow2 (-52 - 54)) by (rewrite <- U2; reflexivity).
        apply RNX_err_pow. rewrite U1. exact W2. }
      apply Hgoal. nra.
    * (* (c) |v| > 2u *)
      destruct (Rle_or_lt 1 (Rabs p * (1 - u))) as [Q1|Q1].
      -- assert (Hev : Rabs (c - v) <= 2 * (u * u)).
         { rewrite Ec, <- U105. replace (-105)%Z with (-51 - 54)%Z by reflexivity.
           apply RNX_err_pow. rewrite U51. clear - HW Hcl P2 Hu0. nra. }
         apply Hgoal. nra.
      -- (* v is within u (P - 1) of the binary64 number 2u (of its sign) *)
         assert (Hev : Rabs (c - v) <= Rabs v - 2 * u).
         { rewrite Ec.
           destruct (Rle_or_lt 0 v) as [Vp|Vn].
           - apply Rle_trans with (Rabs (2 * u - v)).
             + apply RNX_nearest. rewrite <- U1. apply fmtX_pow2.
             + rewrite (Rabs_pos_eq v) in W2 |- * by lra.
               rewrite Rabs_minus_sym, (Rabs_pos_eq (v - 2 * u)) by lra. lra.
           - apply Rle_trans with (Rabs (- (2 * u) - v)).
             + apply RNX_nearest. rewrite <- U1. apply generic_format_opp, fmtX_pow2.
             + rewrite (Rabs_left v) in W2 |- * by lra.
               rewrite (Rabs_pos_eq (- (2 * u) - v)) by lra. lra. }
         assert (Hp1 : Rabs p - 1 < u * Rabs p) by lra.
         apply Hgoal.
         apply Rle_trans with (u * (Rabs p - 1)); [lra|].
         apply Rle_trans with (u * (u * Rabs p)); [apply Rmult_le_compat_l; lra|].
         replace (u * (u * Rabs p)) with ((u * u) * Rabs p) by ring.
         replace (2 * (u * u) * (Rabs p * (1 - u))) with ((u * u) * (2 * Rabs p * (1 - u))) by ring.
         apply Rmult_le_compat_l; [lra|]. clear - HP1 Hu Hu0. nra.
- destruct Rc as [Ec|[Vs Cs]].
  + rewrite Ec, U50. apply RNX_abs_le; [rewrite <- U50; apply fmtX_pow2|].
    lra.
  + rewrite U50. pose proof (Rabs_triang_inv c v). lra.
Qed.

Lemma cert1_normal : forall mx my,
  1 <= Rabs (RNX mx) < 2 -> 1 <= Rabs (RNX my) <= 2 ->
  let m := RNX mx in
  let ch := RNX (m * RNX my) in
  let c := RNX ((m * RNX my - ch) + (mx - m) * RNX my) in
  Rabs (ch + c - mx * RNX my) <= K1 * Rabs (mx * RNX my) /\ Rabs c <= pow2 (-50).
Proof.
intros mx my Hm Hy m ch c. apply (m1_core mx my c Hm Hy). left. reflexivity.
Qed.

Lemma cert1_underflow : forall mx my c,
  1 <= Rabs (RNX mx) < 2 -> 1 <= Rabs (RNX my) <= 2 ->
  let m := RNX mx in
  let ch := RNX (m * RNX my) in
  let v := (m * RNX my - ch) + (mx - m) * RNX my in
  Rabs v <= pow2 (-62) -> Rabs (c - v) <= pow2 (-115) ->
  Rabs (ch + c - mx * RNX my) <= K1 * Rabs (mx * RNX my) /\ Rabs c <= pow2 (-50).
Proof.
intros mx my c Hm Hy m ch v Hv Hcv. apply (m1_core mx my c Hm Hy). right. split; assumption.
Qed.

Section Binary64.

Variables xh xl y : R.
Hypothesis Fxh : fmt xh.
Hypothesis Fy : fmt y.
Hypothesis Nrm : xh = RN (xh + xl).
Hypothesis Rngx : pow2 (-480) <= Rabs xh <= pow2 480.
Hypothesis Rngy : pow2 (-480) <= Rabs y <= pow2 480.

Lemma M1_main :
  let ch := RN (xh * y) in
  let cl1 := RN (xh * y - ch) in
  let c := RN (xl * y + cl1) in
  let zh := RN (ch + c) in
  let w := RN (zh - ch) in
  let zl := RN (c - w) in
  Rabs (zh + zl - (xh + xl) * y) <= K1 * Rabs ((xh + xl) * y) /\
  cl1 = xh * y - ch /\ zh + zl = ch + c /\ zh = RN (zh + zl) /\
  Rabs ch <= pow2 965 /\ Rabs cl1 <= pow2 965 /\ Rabs c <= pow2 965 /\
  Rabs zh <= pow2 965 /\ Rabs w <= pow2 965 /\ Rabs zl <= pow2 965.
Proof.
intros ch cl1 c zh w zl.
destruct (scale_operand xh xl Nrm Rngx) as [Hk1 [Hxhm [Hx Hm]]].
set (k1 := (mag radix2 xh - 1)%Z) in *.
set (mx := (xh + xl) * pow2 (- k1)) in *.
assert (Ny : y = RN (y + 0)) by (rewrite Rplus_0_r; symmetry; apply round_generic; [apply valid_rnd_N|exact Fy]).
destruct (scale_operand y 0 Ny Rngy) as [Hk2 [Hym [_ Hmy]]].
set (k2 := (mag radix2 y - 1)%Z) in *.
set (my := (y + 0) * pow2 (- k2)) in *.
set (m := RNX mx) in *. set (ym := RNX my) in *.
assert (Hm' : 1 <= Rabs m < 2).
{ split; [lra|].
  assert (H : Rabs xh < pow2 (k1 + 1)).
  { unfold k1. replace (mag radix2 xh - 1 + 1)%Z with (mag radix2 xh : Z) by ring. apply bpow_mag_gt. }
  rewrite Hxhm, Rabs_mult, (Rabs_pos_eq (pow2 k1)), pow2_plus, pow2_1 in H by (apply Rlt_le, pow2_pos).
  pose proof (pow2_pos k1) as P. clear - H P. nra. }
set (S := pow2 (k1 + k2)).
assert (HS : S = pow2 k1 * pow2 k2) by (unfold S; apply pow2_plus).
assert (HSpos : 0 < S) by apply pow2_pos.
assert (HSle : S <= pow2 960) by (apply pow2_le; lia).
set (iS := pow2 (- (k1 + k2))).
assert (HiS : S * iS = 1).
{ unfold S, iS. rewrite <- pow2_plus. replace (k1 + k2 + - (k1 + k2))%Z with 0%Z by ring.
  apply pow2_0. }
assert (HiSle : iS <= pow2 960) by (apply pow2_le; lia).
assert (Hxl : xl = pow2 k1 * (mx - m)).
{ replace xl with ((xh + xl) - xh) by ring. rewrite Hx, Hxhm. ring. }
(* step 1 *)
set (chs := RNX (m * ym)).
assert (Hpr : xh * y = S * (m * ym)) by (rewrite Hxhm, Hym, HS; ring).
assert (Hmym : 1 <= Rabs (m * ym)) by (rewrite Rabs_mult; nra).
assert (Hch : ch = S * chs).
{ unfold ch, chs. rewrite Hpr, RN_RNX; [exact (RNX_scale (k1 + k2) (m * ym))|].
  rewrite Rabs_mult, (Rabs_pos_eq S) by lra.
  assert (pow2 (-1022) <= pow2 (-960)) by (apply pow2_le; lia).
  assert (pow2 (-960) <= S) by (apply pow2_le; lia). nra. }
assert (Hcl1 : cl1 = xh * y - ch).
{ unfold cl1. apply round_generic; [apply valid_rnd_N|].
  replace (xh * y - ch) with (- (RN (xh * y) - xh * y)) by (unfold ch; ring).
  apply generic_format_opp.
  apply (mult_error_FLT radix2 (-1074) 53 ZnearestE xh y Fxh Fy).
  intros _. rewrite Hpr, Rabs_mult, (Rabs_pos_eq S) by lra.
  assert (pow2 (-1074 + 2 * 53 - 1) <= pow2 (-960)) by (apply pow2_le; lia).
  assert (pow2 (-960) <= S) by (apply pow2_le; lia). nra. }
(* step 2 *)
set (vs := (m * ym - chs) + (mx - m) * ym).
assert (Hv : xl * y + cl1 = S * vs).
{ rewrite Hcl1, Hch, Hpr, Hxl, Hym, HS. unfold vs. ring. }
set (cs := c * iS).
assert (Hc : c = S * cs) by (unfold cs; transitivity (S * iS * c); [rewrite HiS; ring|ring]).
assert (Hcert : Rabs (chs + cs - mx * ym) <= K1 * Rabs (mx * ym) /\ Rabs cs <= pow2 (-50)).
{ destruct (Rle_or_lt (pow2 (-1022)) (Rabs (S * vs))) as [Hn|Hu].
  - assert (Hcs : cs = RNX vs).
    { unfold cs, c. rewrite Hv, (RN_RNX _ Hn).
      change (RNX (pow2 (k1 + k2) * vs) * iS = RNX vs).
      rewrite (RNX_scale (k1 + k2) vs). fold S.
      transitivity (S * iS * RNX vs); [ring|rewrite HiS; ring]. }
    rewrite Hcs. exact (cert1_normal mx my Hm' Hmy).
  - assert (He : Rabs (c - S * vs) <= pow2 (-1075)).
    { unfold c. rewrite Hv.
      apply Rle_trans with (/ 2 * ulp radix2 fexp (S * vs));
        [apply error_le_half_ulp; exact valid_exp_binary64|].
      rewrite ulp_FLT_small; [|reflexivity|].
      - replace (pow2 (-1075)) with (/ 2 * pow2 (-1074)); [lra|].
        replace (-1075)%Z with (-1 + -1074)%Z by reflexivity. rewrite pow2_plus. reflexivity.
      - apply Rlt_le_trans with (pow2 (-1022)); [exact Hu|]. apply pow2_le. lia. }
    apply (cert1_underflow mx my cs Hm' Hmy).
    + change (Rabs vs <= pow2 (-62)).
      replace vs with ((S * vs) * iS) by (transitivity (S * iS * vs); [ring|rewrite HiS; ring]).
      rewrite Rabs_mult, (Rabs_pos_eq iS) by (apply Rlt_le, pow2_pos).
      replace (pow2 (-62)) with (pow2 (-1022) * pow2 960) by (rewrite <- pow2_plus; reflexivity).
      pose proof (pow2_pos (-1022)). assert (0 < iS) by apply pow2_pos. nra.
    + change (Rabs (cs - vs) <= pow2 (-115)).
      replace (cs - vs) with ((c - S * vs) * iS)
        by (unfold cs; transitivity (c * iS - S * iS * vs); [ring|rewrite HiS; ring]).
      rewrite Rabs_mult, (Rabs_pos_eq iS) by (apply Rlt_le, pow2_pos).
      replace (pow2 (-115)) with (pow2 (-1075) * pow2 960) by (rewrite <- pow2_plus; reflexivity).
      pose proof (pow2_pos (-1075)). pose proof (Rabs_pos (c - S * vs)).
      assert (0 < iS) by apply pow2_pos. nra. }
destruct Hcert as [Hrel Hcs].
(* step 3 *)
assert (Hchs1 : 1 <= Rabs chs).
{ unfold chs. apply abs_round_ge_generic; [apply FLX_exp_valid; reflexivity|apply valid_rnd_N| |exact Hmym].
  replace 1 with (pow2 0) by reflexivity. apply generic_format_bpow. unfold FLX_exp. lia. }
assert (Hchs4 : Rabs chs <= 4).
{ unfold chs. apply abs_round_le_generic; [apply FLX_exp_valid; reflexivity|apply valid_rnd_N| |].
  - replace 4 with (pow2 2) by reflexivity. apply generic_format_bpow. unfold FLX_exp. lia.
  - rewrite Rabs_mult. nra. }
assert (Hcch : Rabs c <= Rabs ch).
{ rewrite Hc, Hch, !Rabs_mult, (Rabs_pos_eq S) by lra.
  assert (pow2 (-50) <= 1) by (rewrite <- pow2_0; apply pow2_le; lia). nra. }
assert (Hfs : zh + zl = ch + c).
{ unfold zl, w, zh.
  replace (RN (ch + c) - ch) with (- (ch - RN (ch + c))) by ring.
  rewrite round_NE_opp.
  replace (c - - RN (ch - RN (ch + c))) with (c + RN (ch - RN (ch + c))) by ring.
  exact (Fast2Sum_correct (-1074) 53 (fun z => negb (Z.even z)) eq_refl
           ltac:(lia) choice_NE_sym ch c (fmt_RN _) (fmt_RN _) Hcch). }
(* magnitudes *)
assert (P3 : pow2 963 = 8 * pow2 960) by (replace 8 with (pow2 3) by reflexivity; rewrite <- pow2_plus; reflexivity).
assert (P4 : pow2 964 = 16 * pow2 960) by (replace 16 with (pow2 4) by reflexivity; rewrite <- pow2_plus; reflexivity).
assert (P5 : pow2 965 = 32 * pow2 960) by (replace 32 with (pow2 5) by reflexivity; rewrite <- pow2_plus; reflexivity).
assert (P50 : pow2 (-50) <= 1) by (rewrite <- pow2_0; apply pow2_le; lia).
pose proof (pow2_pos 960).
assert (Bch : Rabs ch <= 4 * pow2 960).
{ rewrite Hch, Rabs_mult, (Rabs_pos_eq S) by lra. nra. }
assert (Bc : Rabs c <= pow2 960).
{ rewrite Hc, Rabs_mult, (Rabs_pos_eq S) by lra. nra. }
assert (Bpr : Rabs (xh * y) <= 4 * pow2 960).
{ rewrite Hpr, Rabs_mult, (Rabs_pos_eq S) by lra.
  assert (Rabs (m * ym) <= 4) by (rewrite Rabs_mult; nra).
  apply Rle_trans with (pow2 960 * 4); [apply Rmult_le_compat; try lra; apply Rabs_pos|lra]. }
assert (Bzh : Rabs zh <= pow2 963).
{ apply RN_abs_le; [lia|]. rewrite P3.
  apply Rle_trans with (Rabs ch + Rabs c); [apply Rabs_triang|lra]. }
assert (Bw : Rabs w <= pow2 964).
{ apply RN_abs_le; [lia|]. rewrite P4, P3 in *.
  unfold Rminus. apply Rle_trans with (Rabs zh + Rabs (- ch)); [apply Rabs_triang|].
  rewrite Rabs_Ropp. lra. }
assert (Bzl : Rabs zl <= pow2 965).
{ apply RN_abs_le; [lia|]. rewrite P5, P4 in *.
  unfold Rminus. apply Rle_trans with (Rabs c + Rabs (- w)); [apply Rabs_triang|].
  rewrite Rabs_Ropp. lra. }
repeat split.
- rewrite Hfs, Hch, Hc, Hx, Hym.
  replace (S * chs + S * cs - pow2 k1 * mx * (pow2 k2 * ym)) with (S * (chs + cs - mx * ym))
    by (rewrite HS; ring).
  replace (pow2 k1 * mx * (pow2 k2 * ym)) with (S * (mx * ym)) by (rewrite HS; ring).
  rewrite !(Rabs_mult S), (Rabs_pos_eq S) by lra.
  assert (0 <= K1) by (unfold K1, M1_K; pose proof (pow2_pos (-106)); lra). nra.
- exact Hcl1.
- exact Hfs.
- rewrite Hfs. reflexivity.
- rewrite P5. lra.
- rewrite Hcl1, P5. unfold Rminus.
  apply Rle_trans with (Rabs (xh * y) + Rabs (- ch)); [apply Rabs_triang|].
  rewrite Rabs_Ropp. lra.
- rewrite P5. lra.
- assert (pow2 963 <= pow2 965) by (apply pow2_le; lia). lra.
- assert (pow2 964 <= pow2 965) by (apply pow2_le; lia). lra.
- exact Bzl.
Qed.

End Binary64.

Theorem M1_binary64 : forall xh xl y,
  fmt xh -> fmt y -> xh = RN (xh + xl) ->
  pow2 (-480) <= Rabs xh <= pow2 480 -> pow2 (-480) <= Rabs y <= pow2 480 ->
  let '(ch, cl1, c, zh, w, zl) := m1_steps xh xl y in
  Rabs (zh + zl - (xh + xl) * y) <= K1 * Rabs ((xh + xl) * y) /\
  cl1 = xh * y - ch /\ zh + zl = ch + c /\ zh = RN (zh + zl) /\
  Rabs ch <= pow2 965 /\ Rabs cl1 <= pow2 965 /\ Rabs c <= pow2 965 /\
  Rabs zh <= pow2 965 /\ Rabs w <= pow2 965 /\ Rabs zl <= pow2 965.
Proof.
intros xh xl y Fxh Fy Nrm Rngx Rngy.
exact (M1_main xh xl y Fxh Fy Nrm Rngx Rngy).
Qed.

Print Assumptions M1_binary64.
