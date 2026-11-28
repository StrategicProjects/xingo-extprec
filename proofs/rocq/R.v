(** * Algorithm R ([√dd], SQRTDWtoDW, Chapter 11.2) in binary64

    Statement ([R_binary64] at the end). Let [x_h], [x_l] be binary64
    numbers with [x_h = RN(x_h + x_l)] and [2^-480 <= x_h <= 2^480] (a
    positive operand in the safe range). Let the steps of R be, as in
    [DoubleDouble::sqrt] ([src/dd.rs]):

    1. [s_h = RN(√x_h)];
    2. [ρ1 = RN(x_h - s_h s_h)] (one FMA); [ρ2 = RN(x_l + ρ1)];
    3. [t = RN(2 s_h)]; [s_l = RN(ρ2 / t)]; [z_h = RN(s_h + s_l)];
       [w = RN(z_h - s_h)]; [z_l = RN(s_l - w)].

    Then [|z_h + z_l - √x| <= (25/8) u² √x] with [x = x_h + x_l] (the bound of
    [ERROR_BOUNDS], LLMPR Theorem 3.6); [ρ1], [t] and the Fast2Sum are exact,
    [z_h = RN(z_h + z_l)], and every rounded intermediate result is at most
    [2^965] in magnitude.

    Method. With [x_h = 4^k m], [1 <= m < 4], Gappa proves the bound for
    the scaled computation with an unbounded exponent (one Newton step: the
    two roundings of steps 2 and 3 plus [(√x - s_h)² / (2 s_h)]), in four
    cases: [ρ2] rounded or exact (in binary64 a sum of two binary64 numbers
    below [2^-1022] is exact), and [s_l] normal or underflowing. This file
    derives those cases from binary64, proves [ρ1] exact (Flocq's
    [sqrt_error_FLX_N], and the grid of multiples of [2^-104] when the
    remainder would be tiny), and discharges Gappa's rewriting hints, which
    involve [√]. *)

From Stdlib Require Import Reals Psatz ZArith Classical_Prop.
From Flocq Require Import Core Mult_error Div_sqrt_error Pff2Flocq.
From Gappa Require Import Gappa_definitions.
From XP Require Import Model M3 Lemmas.
Require XP.r_normal_normal XP.r_exact_normal XP.r_normal_underflow XP.r_exact_underflow.
From XP Require Import r_normal_normal_unfold r_exact_normal_unfold
  r_normal_underflow_unfold r_exact_underflow_unfold.

Open Scope R_scope.

(** The constant of the bound, [25/8 u² = 25 · 2^-109]. *)
Definition R_K := 25 * pow2 (-109).

(** ** The Gappa certificates, restated *)

Definition r_cert_goal (mx sl : R) :=
  let sh := RNX (sqrt (RNX mx)) in
  (exists e, -25 * pow2 (-109) <= e <= 25 * pow2 (-109) /\ sh + sl = sqrt mx * (1 + e)) /\
  (0 <= Rabs sl <= pow2 (-50)) /\ (1 <= sh <= 2).

Lemma r_cert_goal_use : forall mx sl, r_cert_goal mx sl ->
  let sh := RNX (sqrt (RNX mx)) in
  Rabs (sh + sl - sqrt mx) <= R_K * sqrt mx /\ Rabs sl <= pow2 (-50) /\ 1 <= sh <= 2.
Proof.
intros mx sl [[e [He Hr]] [Hs Hh]] sh.
split; [|split; [exact (proj2 Hs)|exact Hh]].
fold sh in Hr. rewrite Hr.
replace (sqrt mx * (1 + e) - sqrt mx) with (sqrt mx * e) by ring.
rewrite Rabs_mult, (Rabs_pos_eq (sqrt mx)) by apply sqrt_pos.
rewrite Rmult_comm. unfold R_K. apply Rmult_le_compat_r; [apply sqrt_pos|]. apply Rabs_le. lra.
Qed.

(** The three rewriting hints of the scripts, as Rocq identities. *)
Ltac r_hint1 :=
  intros Hsh Hmx; pose proof (sqrt_sqrt _ (Rge_le _ _ Hmx)) as HS;
  field_simplify_eq; [nra|exact Hsh].
Ltac r_hint2 :=
  intros Hmx Hm0;
  pose proof (sqrt_sqrt _ (Rge_le _ _ Hmx)) as HS;
  pose proof (sqrt_sqrt _ (Rge_le _ _ Hm0)) as HS';
  match goal with |- _ = (?a - ?b) / (sqrt ?a + sqrt ?b) + _ =>
    destruct (Req_dec (sqrt a + sqrt b) 0) as [Z|Z];
    [ pose proof (sqrt_pos a); pose proof (sqrt_pos b);
      rewrite Z; unfold Rdiv; rewrite Rinv_0, Rmult_0_r; lra
    | field_simplify_eq; [nra|exact Z] ] end.
Ltac r_hint3 :=
  intros Hm0; pose proof (sqrt_sqrt _ (Rge_le _ _ Hm0)) as HS'; nra.

Lemma cert_r_nn : forall mx, 1 <= RNX mx <= 4 ->
  let m := RNX mx in let sh := RNX (sqrt m) in
  let sl := RNX (RNX (mx - m + (m - sh * sh)) / (2 * sh)) in
  Rabs (sh + sl - sqrt mx) <= R_K * sqrt mx /\ Rabs sl <= pow2 (-50) /\ 1 <= sh <= 2.
Proof.
intros mx Hm m sh sl. apply r_cert_goal_use.
apply NNPP. intros H. unfold r_cert_goal in H.
apply (XP.r_normal_normal.l1 mx); unfold_r_normal_normal.
(* the hints Gappa used (not always all three), then the conclusion *)
all: try (solve [r_hint1 | r_hint2 | r_hint3]).
norm_pow2. split; [lra|]. tauto.
Qed.

Lemma cert_r_en : forall mx, 1 <= RNX mx <= 4 ->
  let m := RNX mx in let sh := RNX (sqrt m) in
  let sl := RNX ((mx - m + (m - sh * sh)) / (2 * sh)) in
  Rabs (sh + sl - sqrt mx) <= R_K * sqrt mx /\ Rabs sl <= pow2 (-50) /\ 1 <= sh <= 2.
Proof.
intros mx Hm m sh sl. apply r_cert_goal_use.
apply NNPP. intros H. unfold r_cert_goal in H.
apply (XP.r_exact_normal.l1 mx); unfold_r_exact_normal.
(* the hints Gappa used (not always all three), then the conclusion *)
all: try (solve [r_hint1 | r_hint2 | r_hint3]).
norm_pow2. split; [lra|]. tauto.
Qed.

Lemma cert_r_nu : forall mx sl, 1 <= RNX mx <= 4 ->
  let m := RNX mx in let sh := RNX (sqrt m) in
  let v := RNX (mx - m + (m - sh * sh)) / (2 * sh) in
  Rabs v <= pow2 (-62) -> Rabs (sl - v) <= pow2 (-115) ->
  Rabs (sh + sl - sqrt mx) <= R_K * sqrt mx /\ Rabs sl <= pow2 (-50) /\ 1 <= sh <= 2.
Proof.
intros mx sl Hm m sh v Hv Hsv. apply r_cert_goal_use.
apply NNPP. intros H. unfold r_cert_goal in H.
apply (XP.r_normal_underflow.l1 mx sl); unfold_r_normal_underflow.
all: try (solve [r_hint1 | r_hint2 | r_hint3]).
norm_pow2.
assert (0 <= Rabs v) by apply Rabs_pos. assert (0 <= Rabs (sl - v)) by apply Rabs_pos.
unfold v, sh, m in *.
split; [split; [split|]|]; [lra|lra|lra|tauto].
Qed.

Lemma cert_r_eu : forall mx sl, 1 <= RNX mx <= 4 ->
  let m := RNX mx in let sh := RNX (sqrt m) in
  let v := (mx - m + (m - sh * sh)) / (2 * sh) in
  Rabs v <= pow2 (-62) -> Rabs (sl - v) <= pow2 (-115) ->
  Rabs (sh + sl - sqrt mx) <= R_K * sqrt mx /\ Rabs sl <= pow2 (-50) /\ 1 <= sh <= 2.
Proof.
intros mx sl Hm m sh v Hv Hsv. apply r_cert_goal_use.
apply NNPP. intros H. unfold r_cert_goal in H.
apply (XP.r_exact_underflow.l1 mx sl); unfold_r_exact_underflow.
all: try (solve [r_hint1 | r_hint2 | r_hint3]).
norm_pow2.
assert (0 <= Rabs v) by apply Rabs_pos. assert (0 <= Rabs (sl - v)) by apply Rabs_pos.
unfold v, sh, m in *.
split; [split; [split|]|]; [lra|lra|lra|tauto].
Qed.

(** ** From the scaled cases to binary64 *)

(** A 53-bit number of magnitude at least 1 is a multiple of [2^-52]. *)
Lemma fmtX_grid : forall a, fmtX a -> 1 <= Rabs a -> exists n, a = IZR n * pow2 (-52).
Proof.
intros a Fa Ha.
assert (Ha0 : a <> 0) by (intro Z; rewrite Z, Rabs_R0 in Ha; lra).
assert (Hmag : (1 <= mag radix2 a)%Z).
{ apply mag_ge_bpow. change (pow2 0 <= Rabs a). rewrite pow2_0. exact Ha. }
unfold generic_format, F2R, scaled_mantissa, cexp in Fa. cbn [Defs.Fnum Defs.Fexp] in Fa.
unfold FLX_exp in Fa.
set (t := Ztrunc (a * pow2 (- (mag radix2 a - 53)))) in Fa.
exists (t * Zpower radix2 (mag radix2 a - 53 + 52))%Z.
rewrite Fa at 1. rewrite mult_IZR, IZR_Zpower by lia.
rewrite Rmult_assoc, <- pow2_plus. f_equal. f_equal. ring.
Qed.

(** An even scaling of a positive operand in the safe range. *)
Lemma scale_even : forall xh xl,
  xh = RN (xh + xl) -> pow2 (-480) <= xh <= pow2 480 ->
  let k := Z.div (mag radix2 xh - 1) 2 in
  let mx := (xh + xl) * pow2 (- (k + k)) in
  (-240 <= k <= 240)%Z /\ xh = pow2 (k + k) * RNX mx /\ xh + xl = pow2 (k + k) * mx /\
  1 <= RNX mx < 4.
Proof.
intros xh xl Nrm Rng k mx.
assert (Hxh0 : 0 < xh) by (pose proof (pow2_pos (-480)); lra).
set (e := (mag radix2 xh - 1)%Z) in *.
assert (He1 : pow2 e <= xh).
{ rewrite <- (Rabs_pos_eq xh) by lra. apply bpow_mag_le. lra. }
assert (He2 : xh < pow2 (e + 1)).
{ rewrite <- (Rabs_pos_eq xh) at 1 by lra. unfold e.
  replace (mag radix2 xh - 1 + 1)%Z with (mag radix2 xh : Z) by ring. apply bpow_mag_gt. }
assert (He : (-480 <= e <= 480)%Z).
{ split.
  - assert (-480 < e + 1)%Z; [|lia]. apply lt_bpow with radix2. lra.
  - apply le_bpow with radix2. lra. }
assert (Hk : (k + k <= e <= k + k + 1)%Z) by (unfold k; pose proof (Z.div_mod e 2 ltac:(lia)); pose proof (Z.mod_pos_bound e 2 ltac:(lia)); lia).
assert (Hkk : pow2 (k + k) * pow2 (- (k + k)) = 1).
{ rewrite <- pow2_plus. replace (k + k + - (k + k))%Z with 0%Z by ring. apply pow2_0. }
assert (Hx : xh + xl = pow2 (k + k) * mx).
{ unfold mx. transitivity ((pow2 (k + k) * pow2 (- (k + k))) * (xh + xl)); [rewrite Hkk; ring|ring]. }
assert (Hxbig : pow2 (-1022) <= Rabs (xh + xl)).
{ destruct (Rle_or_lt (pow2 (-1022)) (Rabs (xh + xl))) as [H|H]; [exact H|].
  assert (H' : Rabs (RN (xh + xl)) <= pow2 (-1022)) by (apply RN_abs_le; [lia|lra]).
  rewrite <- Nrm, Rabs_pos_eq in H' by lra.
  assert (pow2 (-1022) < pow2 (-480)) by (apply bpow_lt; lia). lra. }
assert (Hxhm : xh = pow2 (k + k) * RNX mx).
{ rewrite Nrm at 1. rewrite (RN_RNX _ Hxbig), Hx. exact (RNX_scale (k + k) mx). }
split; [lia|split; [exact Hxhm|split; [exact Hx|]]].
assert (P0 : 0 < pow2 (k + k)) by apply pow2_pos.
assert (L : pow2 (k + k) <= pow2 e) by (apply pow2_le; lia).
assert (U : pow2 (e + 1) <= pow2 (k + k) * 4).
{ replace 4 with (pow2 2) by reflexivity. rewrite <- pow2_plus. apply pow2_le. lia. }
rewrite Hxhm in He1, He2. split; nra.
Qed.

(** Algorithm R as written in [src/dd.rs]. *)
Definition r_steps (xh xl : R) :=
  let sh := RN (sqrt xh) in
  let r1 := RN (xh - sh * sh) in
  let r2 := RN (xl + r1) in
  let t := RN (2 * sh) in
  let sl := RN (r2 / t) in
  let zh := RN (sh + sl) in
  let w := RN (zh - sh) in
  let zl := RN (sl - w) in
  (sh, r1, r2, t, sl, zh, w, zl).

Section Binary64.

Variables xh xl : R.
Hypothesis Fxh : fmt xh.
Hypothesis Fxl : fmt xl.
Hypothesis Nrm : xh = RN (xh + xl).
Hypothesis Rng : pow2 (-480) <= xh <= pow2 480.

Lemma R_main :
  let sh := RN (sqrt xh) in
  let r1 := RN (xh - sh * sh) in
  let r2 := RN (xl + r1) in
  let t := RN (2 * sh) in
  let sl := RN (r2 / t) in
  let zh := RN (sh + sl) in
  let w := RN (zh - sh) in
  let zl := RN (sl - w) in
  Rabs (zh + zl - sqrt (xh + xl)) <= R_K * sqrt (xh + xl) /\
  r1 = xh - sh * sh /\ t = 2 * sh /\ zh + zl = sh + sl /\ zh = RN (zh + zl) /\
  Rabs sh <= pow2 965 /\ Rabs r1 <= pow2 965 /\ Rabs r2 <= pow2 965 /\ Rabs t <= pow2 965 /\
  Rabs sl <= pow2 965 /\ Rabs zh <= pow2 965 /\ Rabs w <= pow2 965 /\ Rabs zl <= pow2 965.
Proof.
intros sh r1 r2 t sl zh w zl.
destruct (scale_even xh xl Nrm Rng) as [Hk [Hxhm [Hx Hm]]].
set (k := Z.div (mag radix2 xh - 1) 2) in *.
set (mx := (xh + xl) * pow2 (- (k + k))) in *.
set (m := RNX mx) in *.
set (s := pow2 (k + k)) in *. set (q := pow2 k).
assert (Hq0 : 0 < q) by apply pow2_pos.
assert (Hs : s = q * q) by (unfold s, q; apply pow2_plus).
assert (Hs0 : 0 < s) by apply pow2_pos.
assert (Fm : fmtX m) by apply fmtX_RNX.
(* step 1: sh = q shs *)
assert (Hsq : sqrt xh = q * sqrt m).
{ rewrite Hxhm, Hs, sqrt_mult_alt, sqrt_square by (nra || lra). reflexivity. }
set (shs := RNX (sqrt m)).
assert (Hsm : 1 <= sqrt m < 2).
{ split.
  - rewrite <- sqrt_1. apply sqrt_le_1_alt. lra.
  - replace 2 with (sqrt 4) by (replace 4 with (2 * 2) by ring; rewrite sqrt_square; lra).
    apply sqrt_lt_1_alt. lra. }
assert (Hsh : sh = q * shs).
{ unfold sh. rewrite Hsq. unfold q, shs.
  destruct (RN_scaled k (sqrt m) ltac:(lia)) as [E|[Z _]]; [exact E|].
  exfalso. rewrite Rabs_pos_eq in Z by lra.
  assert (pow2 (-62) < 1) by (rewrite <- pow2_0; apply bpow_lt; lia). lra. }
assert (Hshs : 1 <= shs <= 2).
{ split.
  - unfold shs. rewrite <- (Rabs_pos_eq (RNX _)).
    + apply RNX_abs_ge; [rewrite <- pow2_0; apply fmtX_pow2|rewrite Rabs_pos_eq; lra].
    + apply Rle_trans with 1; [lra|]. rewrite <- pow2_0 at 1. apply round_ge_generic;
        [apply FLX_exp_valid; reflexivity|apply valid_rnd_N|apply fmtX_pow2|rewrite pow2_0; lra].
  - unfold shs. apply round_le_generic;
      [apply FLX_exp_valid; reflexivity|apply valid_rnd_N|replace 2 with (pow2 1) by reflexivity; apply fmtX_pow2|lra]. }
(* step 2: r1 is exact *)
set (w1 := m - shs * shs).
assert (Hr1v : xh - sh * sh = s * w1) by (rewrite Hxhm, Hsh, Hs; unfold w1; ring).
assert (Fw1 : fmtX w1).
{ unfold w1, shs. pose proof (sqrt_error_FLX_N radix2 53 (fun z => negb (Z.even z)) eq_refl m Fm) as H.
  unfold Rsqr in H. exact H. }
assert (Hr1 : r1 = xh - sh * sh).
{ unfold r1. apply round_generic; [apply valid_rnd_N|].
  destruct (Rle_or_lt (pow2 (-1022)) (Rabs (xh - sh * sh))) as [Hn|Hsm'].
  - apply generic_format_FLT_FLX; [exact Hn|].
    rewrite Hr1v. replace (s * w1) with (w1 * pow2 (k + k)) by (unfold s; ring).
    apply mult_bpow_exact_FLX; exact Fw1.
  - (* below 2^-1022 the remainder is 0: it is a multiple of 2^-104 *)
    assert (W0 : w1 = 0).
    { destruct (fmtX_grid m Fm ltac:(rewrite Rabs_pos_eq; lra)) as [na Ea].
      destruct (fmtX_grid shs ltac:(apply fmtX_RNX) ltac:(rewrite Rabs_pos_eq; lra)) as [nb Eb].
      set (c := (na * 4503599627370496 - nb * nb)%Z).
      assert (Ew : w1 = IZR c * pow2 (-104)).
      { unfold w1, c. rewrite Ea, Eb, minus_IZR, !mult_IZR.
        replace (IZR 4503599627370496) with (/ pow2 (-52)) by (rewrite <- bpow_opp; reflexivity).
        replace (-104)%Z with (-52 + -52)%Z by reflexivity. rewrite !pow2_plus.
        field. apply Rgt_not_eq, pow2_pos. }
      destruct (Z.eq_dec c 0) as [C|C]; [rewrite Ew, C; ring|].
      exfalso.
      assert (Hc : 1 <= Rabs (IZR c)) by (rewrite <- abs_IZR; apply IZR_le; lia).
      assert (Hwa : pow2 (-104) <= Rabs w1) by (rewrite Ew, Rabs_mult, (Rabs_pos_eq (pow2 (-104))) by (apply Rlt_le, pow2_pos); pose proof (pow2_pos (-104)); nra).
      rewrite Hr1v, Rabs_mult, (Rabs_pos_eq s) in Hsm' by lra.
      assert (pow2 (-480) <= s) by (apply pow2_le; lia).
      assert (pow2 (-480) * pow2 (-104) <= s * Rabs w1) by (apply Rmult_le_compat; try lra; apply Rlt_le, pow2_pos).
      assert (pow2 (-1022) <= pow2 (-480) * pow2 (-104)) by (rewrite <- pow2_plus; apply pow2_le; lia).
      lra. }
    rewrite Hr1v, W0, Rmult_0_r. apply generic_format_0. }
(* step 2: r2 = s r2s, rounded or exact *)
set (ml := mx - m).
assert (Hxl : xl = s * ml) by (unfold ml; replace xl with ((xh + xl) - xh) by ring; rewrite Hx, Hxhm; ring).
set (v2 := ml + w1).
assert (Hr2arg : xl + r1 = s * v2) by (rewrite Hr1, Hxl, Hr1v; unfold v2; ring).
set (r2s := r2 * pow2 (- (k + k))).
assert (Hr2 : r2 = s * r2s).
{ unfold r2s, s. transitivity ((pow2 (k + k) * pow2 (- (k + k))) * r2); [|ring].
  rewrite <- pow2_plus. replace (k + k + - (k + k))%Z with 0%Z by ring. rewrite pow2_0. ring. }
assert (Rr2 : r2s = RNX v2 \/ r2s = v2).
{ destruct (Rle_or_lt (pow2 (-1022)) (Rabs (xl + r1))) as [Hn|Hsm'].
  - left. unfold r2s, r2. rewrite (RN_RNX _ Hn), Hr2arg. unfold s. rewrite RNX_scale.
    transitivity ((pow2 (k + k) * pow2 (- (k + k))) * RNX v2); [ring|].
    rewrite <- pow2_plus. replace (k + k + - (k + k))%Z with 0%Z by ring. rewrite pow2_0. ring.
  - right. unfold r2s, r2.
    rewrite (round_generic _ _ _ (xl + r1)).
    + rewrite Hr2arg. unfold s. transitivity ((pow2 (k + k) * pow2 (- (k + k))) * v2); [ring|].
      rewrite <- pow2_plus. replace (k + k + - (k + k))%Z with 0%Z by ring. rewrite pow2_0. ring.
    + replace (xl + r1) with (xl - (- r1)) by ring.
      apply fmt_sub_small; [exact Fxl|apply generic_format_opp, fmt_RN|].
      replace (xl - - r1) with (xl + r1) by ring.
      apply Rlt_le, Rlt_le_trans with (pow2 (-1022)); [exact Hsm'|apply pow2_le; lia]. }
(* step 3: t = 2 sh, sl = q sls *)
assert (Ht : t = 2 * sh).
{ unfold t. apply round_generic; [apply valid_rnd_N|].
  replace (2 * sh) with (sh * pow2 1) by (rewrite pow2_1; ring).
  apply mult_bpow_exact_FLT; [apply fmt_RN|].
  assert (Hmag : (-239 <= mag radix2 sh)%Z).
  { apply mag_ge_bpow. rewrite Hsh, Rabs_mult, (Rabs_pos_eq q), (Rabs_pos_eq shs) by lra.
    assert (pow2 (-240) <= q) by (apply pow2_le; lia).
    replace (-239 - 1)%Z with (-240)%Z by ring. nra. }
  lia. }
assert (Hslarg : r2 / t = q * (r2s / (2 * shs))).
{ rewrite Ht, Hsh, Hr2, Hs. field. lra. }
set (sls := sl * pow2 (- k)).
assert (Hsl : sl = q * sls).
{ unfold sls, q. transitivity ((pow2 k * pow2 (- k)) * sl); [|ring].
  rewrite <- pow2_plus. replace (k + - k)%Z with 0%Z by ring. rewrite pow2_0. ring. }
assert (Rsl : sls = RNX (r2s / (2 * shs)) \/
              (Rabs (r2s / (2 * shs)) <= pow2 (-62) /\ Rabs (sls - r2s / (2 * shs)) <= pow2 (-115))).
{ unfold sls, sl. rewrite Hslarg. unfold q.
  destruct (RN_scaled k (r2s / (2 * shs)) ltac:(lia)) as [E|E]; [left|right; exact E].
  rewrite E. transitivity ((pow2 k * pow2 (- k)) * RNX (r2s / (2 * shs))); [ring|].
  rewrite <- pow2_plus. replace (k + - k)%Z with 0%Z by ring. rewrite pow2_0. ring. }
(* the four Gappa cases *)
assert (Hm4 : 1 <= m <= 4) by lra.
assert (Hcert : Rabs (shs + sls - sqrt mx) <= R_K * sqrt mx /\ Rabs sls <= pow2 (-50)).
{ destruct Rr2 as [E2|E2]; destruct Rsl as [E3|[V3 W3]].
  - destruct (cert_r_nn mx Hm4) as [A [B _]]. fold m shs in A, B.
    rewrite E3, E2. unfold v2, ml, w1. split; [exact A|exact B].
  - rewrite E2 in V3, W3. unfold v2, ml, w1 in V3, W3.
    destruct (cert_r_nu mx sls Hm4 V3 W3) as [A [B _]]. split; [exact A|exact B].
  - destruct (cert_r_en mx Hm4) as [A [B _]]. fold m shs in A, B.
    rewrite E3, E2. unfold v2, ml, w1. split; [exact A|exact B].
  - rewrite E2 in V3, W3. unfold v2, ml, w1 in V3, W3.
    destruct (cert_r_eu mx sls Hm4 V3 W3) as [A [B _]]. split; [exact A|exact B]. }
destruct Hcert as [Hrel Hsls].
(* the Fast2Sum *)
assert (Hslsh : Rabs sl <= Rabs sh).
{ rewrite Hsl, Hsh, !Rabs_mult, (Rabs_pos_eq q), (Rabs_pos_eq shs) by lra.
  assert (pow2 (-50) <= 1) by (rewrite <- pow2_0; apply pow2_le; lia).
  apply Rmult_le_compat_l; lra. }
assert (Hfs : zh + zl = sh + sl).
{ unfold zl, w, zh.
  replace (RN (sh + sl) - sh) with (- (sh - RN (sh + sl))) by ring.
  rewrite round_NE_opp.
  replace (sl - - RN (sh - RN (sh + sl))) with (sl + RN (sh - RN (sh + sl))) by ring.
  exact (Fast2Sum_correct (-1074) 53 (fun z => negb (Z.even z)) eq_refl
           ltac:(lia) choice_NE_sym sh sl (fmt_RN _) (fmt_RN _) Hslsh). }
(* |x_l| scaled is tiny, so mx > 0 *)
assert (Hml : Rabs ml <= pow2 (-52)).
{ unfold ml, m. rewrite <- Rabs_Ropp, Ropp_minus_distr.
  replace (-52)%Z with (2 - 54)%Z by reflexivity. apply RNX_err_pow.
  replace (pow2 2) with 4 by reflexivity.
  destruct (Rle_or_lt (Rabs mx) 4) as [H|H]; [exact H|].
  assert (H4 : 4 <= Rabs (RNX mx)) by (apply RNX_abs_ge; [replace 4 with (pow2 2) by reflexivity; apply fmtX_pow2|lra]).
  fold m in H4. rewrite Rabs_pos_eq in H4 by lra. lra. }
assert (Hmx0 : 0 <= mx).
{ assert (pow2 (-52) <= 1) by (rewrite <- pow2_0; apply pow2_le; lia).
  replace mx with (m + ml) by (unfold ml; ring). apply Rabs_le_inv in Hml. lra. }
(* magnitudes *)
assert (Hq240 : q <= pow2 240) by (apply pow2_le; lia).
assert (P241 : pow2 241 = 2 * pow2 240) by (replace 2 with (pow2 1) by reflexivity; rewrite <- pow2_plus; reflexivity).
assert (P242 : pow2 242 = 4 * pow2 240) by (replace 4 with (pow2 2) by reflexivity; rewrite <- pow2_plus; reflexivity).
assert (P243 : pow2 243 = 8 * pow2 240) by (replace 8 with (pow2 3) by reflexivity; rewrite <- pow2_plus; reflexivity).
assert (P244 : pow2 244 = 16 * pow2 240) by (replace 16 with (pow2 4) by reflexivity; rewrite <- pow2_plus; reflexivity).
assert (P480 : pow2 480 = pow2 240 * pow2 240) by (rewrite <- pow2_plus; reflexivity).
assert (P485 : pow2 485 = 32 * pow2 480) by (replace 32 with (pow2 5) by reflexivity; rewrite <- pow2_plus; reflexivity).
assert (B965 : forall e, (e <= 965)%Z -> pow2 e <= pow2 965) by (intros e' He'; apply pow2_le; exact He').
pose proof (pow2_pos 240) as P0. pose proof (pow2_pos 480) as P0'.
assert (Bsh : Rabs sh <= 2 * pow2 240).
{ rewrite Hsh, Rabs_mult, (Rabs_pos_eq q), (Rabs_pos_eq shs) by lra.
  apply Rle_trans with (pow2 240 * 2); [apply Rmult_le_compat; lra|lra]. }
assert (Bsl : Rabs sl <= pow2 240).
{ rewrite Hsl, Rabs_mult, (Rabs_pos_eq q) by lra.
  assert (H50 : pow2 (-50) <= 1) by (rewrite <- pow2_0; apply pow2_le; lia).
  pose proof (Rabs_pos sls) as Ps. apply Rle_trans with (pow2 240 * 1); [apply Rmult_le_compat; lra|lra]. }
assert (Bsh2 : Rabs (sh * sh) <= 4 * pow2 480).
{ rewrite Rabs_mult, P480. pose proof (Rabs_pos sh) as Ps.
  apply Rle_trans with ((2 * pow2 240) * (2 * pow2 240)); [apply Rmult_le_compat; lra|lra]. }
assert (Bxh : Rabs xh <= pow2 480) by (pose proof (pow2_pos (-480)); rewrite Rabs_pos_eq; lra).
assert (Br1 : Rabs r1 <= 5 * pow2 480).
{ rewrite Hr1. unfold Rminus. apply Rle_trans with (Rabs xh + Rabs (- (sh * sh))); [apply Rabs_triang|].
  rewrite Rabs_Ropp. lra. }
assert (Bxl : Rabs xl <= pow2 480).
{ rewrite Hxl, Rabs_mult, (Rabs_pos_eq s) by lra.
  assert (pow2 (-52) <= 1) by (rewrite <- pow2_0; apply pow2_le; lia).
  assert (s <= pow2 480) by (apply pow2_le; lia).
  pose proof (Rabs_pos ml) as Pm. apply Rle_trans with (pow2 480 * 1); [apply Rmult_le_compat; lra|lra]. }
assert (Br2 : Rabs r2 <= pow2 485).
{ apply RN_abs_le; [lia|]. rewrite P485.
  apply Rle_trans with (Rabs xl + Rabs r1); [apply Rabs_triang|lra]. }
assert (Bt : Rabs t <= pow2 242) by (rewrite Ht, Rabs_mult, (Rabs_pos_eq 2) by lra; lra).
assert (Bzh : Rabs zh <= pow2 242).
{ apply RN_abs_le; [lia|]. apply Rle_trans with (Rabs sh + Rabs sl); [apply Rabs_triang|lra]. }
assert (Bw : Rabs w <= pow2 243).
{ apply RN_abs_le; [lia|]. unfold Rminus.
  apply Rle_trans with (Rabs zh + Rabs (- sh)); [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. }
assert (Bzl : Rabs zl <= pow2 244).
{ apply RN_abs_le; [lia|]. unfold Rminus.
  apply Rle_trans with (Rabs sl + Rabs (- w)); [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. }
repeat split.
- (* the relative error *)
  rewrite Hfs, Hsh, Hsl, Hx, Hs, sqrt_mult_alt, sqrt_square by (nra || lra).
  replace (q * shs + q * sls - q * sqrt mx) with (q * (shs + sls - sqrt mx)) by ring.
  rewrite Rabs_mult, (Rabs_pos_eq q) by lra.
  apply Rle_trans with (q * (R_K * sqrt mx)); [apply Rmult_le_compat_l; lra|right; ring].
- exact Hr1.
- exact Ht.
- exact Hfs.
- rewrite Hfs. reflexivity.
- apply Rle_trans with (pow2 241); [lra|apply B965; lia].
- apply Rle_trans with (pow2 485); [rewrite P485; lra|apply B965; lia].
- apply Rle_trans with (pow2 485); [exact Br2|apply B965; lia].
- apply Rle_trans with (pow2 242); [exact Bt|apply B965; lia].
- apply Rle_trans with (pow2 240); [exact Bsl|apply B965; lia].
- apply Rle_trans with (pow2 242); [exact Bzh|apply B965; lia].
- apply Rle_trans with (pow2 243); [exact Bw|apply B965; lia].
- apply Rle_trans with (pow2 244); [exact Bzl|apply B965; lia].
Qed.

End Binary64.

Theorem R_binary64 : forall xh xl,
  fmt xh -> fmt xl -> xh = RN (xh + xl) -> pow2 (-480) <= xh <= pow2 480 ->
  let '(sh, r1, r2, t, sl, zh, w, zl) := r_steps xh xl in
  Rabs (zh + zl - sqrt (xh + xl)) <= R_K * sqrt (xh + xl) /\
  r1 = xh - sh * sh /\ t = 2 * sh /\ zh + zl = sh + sl /\ zh = RN (zh + zl) /\
  Rabs sh <= pow2 965 /\ Rabs r1 <= pow2 965 /\ Rabs r2 <= pow2 965 /\ Rabs t <= pow2 965 /\
  Rabs sl <= pow2 965 /\ Rabs zh <= pow2 965 /\ Rabs w <= pow2 965 /\ Rabs zl <= pow2 965.
Proof.
intros xh xl Fxh Fxl Nrm Rng.
exact (R_main xh xl Fxl Nrm Rng).
Qed.

Print Assumptions R_binary64.
