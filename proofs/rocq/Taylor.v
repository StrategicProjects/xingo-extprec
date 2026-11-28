(** * Truncation of the series of Chapter 11.11 (step C7)

    Statements. For each truncated series of [src/elementary.rs], the
    mathematical remainder on the interval of the chapter, relative to the
    polynomial ([exp], [ln]) or to the function ([sin], [atan]), as the
    chapter states it:

    - [exp_series] (step E3 of Algorithm E, [EXP_TERMS] = 11): for
      [|r| <= 0.00543], [|e^r - 1 - P(r)| <= 2^-111 |P(r)|], where
      [P(r) = r + r^2 Q(r)], [Q(r) = sum_{m=2}^{11} r^(m-2)/m!];
      [exp_series_tail]: the tail is at most [1.01 ρ_E^11/12! |r|].
    - [expm1_series] (step M1 of Algorithm M, [EXPM1_TERMS] = 13): for
      [|r| <= 1/64], the same with [m] up to 13 and [2^-114].
    - [ln_series] (step L4 of Algorithm L, step L'1 of [ln_1p],
      [LN_TERMS] = 20): for [|z| <= 0.0218], [|ln(1 + z) - L(z)| <=
      2^-114 |L(z)|], [L(z) = z - z^2 Q(z)], [Q(z) = sum_{m=2}^{20}
      (-z)^(m-2)/m]; [ln_series_tail]: the tail is at most [ζ^20/21 |z| /
      (1 - ζ)] (without [1/(1 - ζ)], the chapter's first wording, it is
      false for [z < 0]).
    - [sin_series] (sine kernel of step S2 of Algorithm K, [SIN_TERMS] =
      14): for [|r| <= 0.7854] (above [π/4 + 2.6·10^-17]), [|sin r - S(r)|
      <= 2^-122 |sin r|], [S(r) = r - r^3 Q_s(r^2)], [Q_s = sum_{m=1}^{14}
      (-r^2)^(m-1)/(2m+1)!]; [sin_series_term]: the remainder is at most the
      first omitted term [|r|^31/31!].
    - [sin_half_series] ([sin (r/2)] in the cosine kernel,
      [SIN_HALF_TERMS] = 11): for [|h| <= 0.3927] (above [π/8]), the
      same with 11 terms and [10^-3 u^2] ([u = 2^-53]).
    - [atan_series] (steps T1 and T2 of Algorithm T, [ATAN_TERMS] = 9): for
      [|t| <= 1/64], [|atan t - A(t)| <= 2^-120 |atan t|], [A(t) = t - t^3
      Q_a(t^2)], [Q_a = sum_{m=1}^{9} (-t^2)^(m-1)/(2m+1)].

    Not covered: the evaluation of the polynomials in double-double (Lemma
    H and the bounds of the theorems of the chapter), the argument reduction
    that produces [r], [z], [h] or [t] and the bound on its size (the
    intervals above are taken from the chapter), the table entries
    [INV_FACT] and [INV_INT] (exact rationals here), and the cut-offs at
    [2^-400]. The statements hold for every real argument in the interval,
    so they apply to the double-double argument the code computes.

    Method. [exp]: Taylor–Lagrange (Coquelicot) on [t ↦ exp(r t)] over
    [[0, 1]], and [|e^r - 1| >= |r| e^-|r|]. [ln] and [atan]: the remainder
    [f] vanishes at 0 and its derivative is [(-t)^N/(1 + t)] or
    [(-t^2)^(T+1)/(1 + t^2)] (a geometric sum), so the mean value theorem
    bounds [|f(z)|] by [k |z|^(n+1)/(n+1)] ([rem_sym]). [sin]: the
    alternating bounds [sin_bound] of the standard library. In each case
    the last inequality, between explicit functions of [a = |x|] on
    [[0, ρ]], is proved by Coq Interval (with big-integer floats, not the
    primitive floats of the kernel). *)

From Stdlib Require Import Reals Psatz ZArith Lia.
From Coquelicot Require Import Coquelicot.
From Interval Require Import Tactic.
Open Scope R_scope.
Fixpoint factZ (n : nat) : Z :=
  match n with O => 1%Z | S k => (Z.of_nat (S k) * factZ k)%Z end.

Lemma INR_fact_Z n : INR (fact n) = IZR (factZ n).
Proof.
  induction n as [|k IH]; [reflexivity|].
  change (fact (S k)) with (S k * fact k)%nat.
  rewrite mult_INR, IH; cbn [factZ]; rewrite mult_IZR, <- INR_IZR_INZ; reflexivity.
Qed.

Lemma deriv_cont f df t : is_derive f t df -> continuity_pt f t.
Proof.
  intros H. apply continuity_pt_filterlim. apply (ex_derive_continuous f t). exists df; exact H.
Qed.

Lemma rem_pos (f df : R -> R) (k : R) (n : nat) (z : R) :
  0 <= z -> f 0 = 0 ->
  (forall t, 0 <= t <= z -> is_derive f t (df t)) ->
  (forall t, 0 <= t <= z -> Rabs (df t) <= k * t ^ n) ->
  Rabs (f z) <= k * z ^ S n / INR (S n).
Proof.
  intros Hz H0 Hd Hb.
  assert (Hn : 0 < INR (S n)) by (apply lt_0_INR; lia).
  assert (key : forall s, Rabs s <= 1 -> s * f z - k * z ^ S n / INR (S n) <= 0).
  { intros s Hs.
    set (g := fun t => s * f t - k * t ^ S n / INR (S n)).
    assert (Dg : forall t, 0 <= t <= z -> is_derive g t (s * df t - k * t ^ n)).
    { intros t Ht. unfold g.
      apply (is_derive_ext (fun t => minus (s * f t) (k * t ^ S n / INR (S n)))).
      { intros u; reflexivity. }
      replace (s * df t - k * t ^ n) with (minus (s * df t) (k * t ^ n)) by reflexivity.
      apply (is_derive_minus (fun t => s * f t) (fun t => k * t ^ S n / INR (S n))).
      - apply is_derive_scal, Hd, Ht.
      - auto_derive; [exact I|]. change (match n with 0%nat => 1 | S _ => INR n + 1 end) with (INR (S n)). field. lra. }
    destruct (MVT_gen g 0 z (fun t => s * df t - k * t ^ n)) as [c [Hc Heq]].
    - intros x Hx. rewrite Rmin_left in Hx by lra; rewrite Rmax_right in Hx by lra.
      apply Dg; lra.
    - intros x Hx. rewrite Rmin_left in Hx by lra; rewrite Rmax_right in Hx by lra.
      apply (deriv_cont _ (s * df x - k * x ^ n)), Dg; lra.
    - rewrite Rmin_left in Hc by lra; rewrite Rmax_right in Hc by lra.
      assert (Hg0 : g 0 = 0) by (unfold g; rewrite H0, pow_i by lia; field; lra).
      change (g z <= 0). rewrite Hg0 in Heq.
      assert (Hdc : s * df c - k * c ^ n <= 0).
      { specialize (Hb c Hc). assert (Rabs (s * df c) <= Rabs (df c)).
        { rewrite Rabs_mult. pose proof (Rabs_pos (df c)). nra. }
        pose proof (Rle_abs (s * df c)). lra. }
      nra. }
  apply Rabs_le. split.
  - pose proof (key (-1) ltac:(unfold Rabs; destruct (Rcase_abs (-1)); lra)). lra.
  - pose proof (key 1 ltac:(rewrite Rabs_R1; lra)). lra.
Qed.

Lemma rem_sym (f df : R -> R) (k rho : R) (n : nat) (z : R) :
  f 0 = 0 ->
  (forall t, Rabs t <= rho -> is_derive f t (df t)) ->
  (forall t, Rabs t <= rho -> Rabs (df t) <= k * Rabs t ^ n) ->
  Rabs z <= rho -> Rabs (f z) <= k * Rabs z ^ S n / INR (S n).
Proof.
  intros H0 Hd Hb Hz. destruct (Rle_or_lt 0 z) as [Hp | Hneg].
  - rewrite (Rabs_pos_eq z Hp) in *. apply (rem_pos f df); auto.
    + intros t Ht. apply Hd. rewrite Rabs_pos_eq; lra.
    + intros t Ht. replace (t ^ n) with (Rabs t ^ n) by (rewrite Rabs_pos_eq; lra). apply Hb. rewrite Rabs_pos_eq; lra.
  - rewrite (Rabs_left z Hneg) in *.
    replace (f z) with ((fun t => f (- t)) (- z)) by (simpl; f_equal; ring).
    apply (rem_pos (fun t => f (- t)) (fun t => - df (- t)) k n (- z)).
    + lra.
    + simpl. rewrite Ropp_0. exact H0.
    + intros t Ht.
      assert (Hopp : is_derive (fun x : R => - x) t (-1)) by (auto_derive; [exact I | ring]).
      replace (- df (- t)) with (scal (-1) (df (- t))) by (unfold scal; simpl; unfold mult; simpl; ring).
      apply (is_derive_comp f (fun x : R => - x)); [|exact Hopp].
      apply Hd. rewrite Rabs_Ropp, Rabs_pos_eq; lra.
    + intros t Ht. rewrite Rabs_Ropp. replace (t ^ n) with (Rabs t ^ n) by (rewrite Rabs_pos_eq; lra).
      replace (Rabs t) with (Rabs (- t)) by apply Rabs_Ropp. apply Hb.
      rewrite Rabs_Ropp, Rabs_pos_eq; lra.
Qed.

Lemma fact_pos n : 0 < INR (fact n).
Proof. apply INR_fact_lt_0. Qed.

(** From a bound [R] on [|f - P|] and a lower bound [V] on [|f|]. *)
Lemma rel_to_series f P R V K :
  Rabs (f - P) <= R -> V <= Rabs f -> R <= K * (V - R) -> 0 <= K ->
  Rabs (f - P) <= K * Rabs P.
Proof.
  intros H1 H2 H3 H4. pose proof (Rabs_triang_inv f (f - P)) as T.
  replace (f - (f - P)) with P in T by ring. nra.
Qed.

Lemma rel_to_value f P R V K :
  Rabs (f - P) <= R -> V <= Rabs f -> R <= K * V -> 0 <= K ->
  Rabs (f - P) <= K * Rabs f.
Proof. intros; nra. Qed.

Lemma is_derive_sum (F dF : nat -> R -> R) N t :
  (forall i, is_derive (F i) t (dF i t)) ->
  is_derive (fun x => sum_f_R0 (fun i => F i x) N) t (sum_f_R0 (fun i => dF i t) N).
Proof.
  intros H. induction N as [|N IH]; [apply H|].
  apply (is_derive_ext (fun x => plus (sum_f_R0 (fun i => F i x) N) (F (S N) x))).
  { intros x; symmetry; apply tech5. }
  rewrite tech5.
  apply (is_derive_plus (fun x => sum_f_R0 (fun i => F i x) N) (F (S N))); [exact IH | apply H].
Qed.

Lemma is_derive_mono c n t :
  is_derive (fun x => c * x ^ S n) t (c * (INR (S n) * t ^ n)).
Proof.
  apply (is_derive_scal (fun x => x ^ S n)).
  replace (INR (S n) * t ^ n) with (INR (S n) * 1 * t ^ Nat.pred (S n)) by (simpl Nat.pred; ring).
  apply (is_derive_pow (fun x => x) (S n) t 1), (is_derive_id t).
Qed.

(** [interval] wants a constant side: [x <= y] from [x - y <= 0]. *)
Ltac interval_diff :=
  match goal with |- ?x <= ?y => apply (Rminus_le x y); interval with (i_prec 64) end.

(** [0 <= K] for the constants below (products of positive rationals and
    inverse powers of two). *)
Ltac positive :=
  apply Rlt_le; repeat first [apply Rmult_lt_0_compat | apply Rinv_0_lt_compat | apply pow_lt | lra].

Ltac compute_fact :=
  repeat match goal with |- context [factZ ?n] =>
    let v := eval vm_compute in (factZ n) in change (factZ n) with v end.

(* ------------------------------------------------------------------ *)
(** ** Exponential *)

Definition exp_Q (N : nat) (r : R) := sum_f_R0 (fun i => r ^ i / INR (fact (i + 2))) (N - 2).
Definition exp_P (N : nat) (r : R) := r + r ^ 2 * exp_Q N r.
Definition exp_T (N : nat) (r : R) := sum_f_R0 (fun m => r ^ m / INR (fact m)) N.

Lemma exp_P_T N r : (2 <= N)%nat -> exp_P N r = exp_T N r - 1.
Proof.
  intros HN. destruct N as [|[|k]]; [lia|lia|]. clear HN.
  unfold exp_P, exp_Q, exp_T. replace (S (S k) - 2)%nat with k by lia.
  induction k as [|k IH].
  - simpl. field.
  - rewrite (tech5 (fun i => r ^ i / INR (fact (i + 2))) k).
    rewrite (tech5 (fun m => r ^ m / INR (fact m)) (S (S k))).
    assert (E : r ^ 2 * (r ^ S k / INR (fact (S k + 2)))
                = r ^ S (S (S k)) / INR (fact (S (S (S k)))))
      by (replace (S k + 2)%nat with (S (S (S k))) by lia; cbn [pow]; field; apply INR_fact_neq_0).
    rewrite Rmult_plus_distr_l, <- E. lra.
Qed.

Lemma Dn_exp r m t : Derive_n (fun t => exp (r * t)) m t = r ^ m * exp (r * t).
Proof.
  revert t. induction m as [|m IH]; intros t; [simpl; ring|].
  cbn [Derive_n]. rewrite (Derive_ext _ (fun t => r ^ m * exp (r * t)) t IH).
  apply is_derive_unique. auto_derive; [exact I|]. simpl; ring.
Qed.

(** Taylor–Lagrange for [exp] at 0, on [t ↦ exp (r t)] over [[0, 1]]. *)
Lemma exp_T_rem N r :
  Rabs (exp r - exp_T N r) <= Rabs r ^ S N / INR (fact (S N)) * exp (Rabs r).
Proof.
  destruct (Taylor_Lagrange (fun t => exp (r * t)) N 0 1 Rlt_0_1) as [c [Hc He]].
  { intros t _ k _. destruct k as [|k]; [exact I|]. cbn [ex_derive_n].
    apply (ex_derive_ext (fun t => r ^ k * exp (r * t))).
    { intros u; symmetry; apply Dn_exp. }
    auto_derive; exact I. }
  replace (r * 1) with r in He by ring.
  rewrite (sum_eq _ (fun m => r ^ m / INR (fact m))) in He.
  2: { intros i _. rewrite Dn_exp, Rminus_0_r, pow1, Rmult_0_r, exp_0. field. apply INR_fact_neq_0. }
  rewrite Dn_exp, Rminus_0_r, pow1 in He. fold (exp_T N r) in He.
  rewrite He.
  set (F := INR (fact (S N))). assert (HF : 0 < F) by apply fact_pos.
  assert (Hrc : r * c <= Rabs r).
  { destruct (Rle_or_lt 0 r); [rewrite Rabs_pos_eq by lra; nra | rewrite Rabs_left by lra; nra]. }
  assert (He2 : exp (r * c) <= exp (Rabs r)).
  { destruct (Req_dec (r * c) (Rabs r)) as [E|E]; [rewrite E; lra | apply Rlt_le, exp_increasing; lra]. }
  replace (exp_T N r + 1 / F * (r ^ S N * exp (r * c)) - exp_T N r)
    with (r ^ S N * exp (r * c) / F) by (field; lra).
  unfold Rdiv. rewrite !Rabs_mult, <- RPow_abs, (Rabs_pos_eq (exp _)) by (apply Rlt_le, exp_pos).
  rewrite (Rabs_pos_eq (/ F)) by (apply Rlt_le, Rinv_0_lt_compat, HF).
  assert (0 <= Rabs r ^ S N) by (apply pow_le, Rabs_pos).
  assert (0 < / F) by (apply Rinv_0_lt_compat, HF).
  assert (Rabs r ^ S N * exp (r * c) <= Rabs r ^ S N * exp (Rabs r)) by (apply Rmult_le_compat_l; lra).
  nra.
Qed.

Lemma exp_m1_lower r : Rabs r * exp (- Rabs r) <= Rabs (exp r - 1).
Proof.
  pose proof (exp_pos r). pose proof (exp_pos (- r)).
  assert (Hm : exp r * exp (- r) = 1)
    by (rewrite <- exp_plus; replace (r + - r) with 0 by ring; apply exp_0).
  pose proof (exp_ineq1_le r). pose proof (exp_ineq1_le (- r)).
  destruct (Rle_or_lt 0 r) as [Hs|Hs].
  - rewrite (Rabs_pos_eq r Hs), (Rabs_pos_eq (exp r - 1)) by lra. nra.
  - rewrite (Rabs_left r Hs), Ropp_involutive, (Rabs_left (exp r - 1)).
    2: { assert (exp r < exp 0) by (apply exp_increasing; lra). rewrite exp_0 in *; lra. }
    assert (exp r * (1 - r) <= exp r * exp (- r)) by (apply Rmult_le_compat_l; lra). nra.
Qed.

Lemma exp_series_gen N K rho r :
  (2 <= N)%nat -> 0 <= K -> Rabs r <= rho ->
  (forall a, 0 <= a <= rho ->
     a ^ N / IZR (factZ (S N)) * exp a * (1 + K) <= K * exp (- a)) ->
  Rabs (exp r - 1 - exp_P N r) <= K * Rabs (exp_P N r).
Proof.
  intros HN HK Hr Hc.
  apply (rel_to_series _ _ (Rabs r ^ S N / INR (fact (S N)) * exp (Rabs r)) (Rabs r * exp (- Rabs r))).
  - rewrite exp_P_T by exact HN. replace (exp r - 1 - (exp_T N r - 1)) with (exp r - exp_T N r) by ring.
    apply exp_T_rem.
  - apply exp_m1_lower.
  - set (a := Rabs r). assert (Ha : 0 <= a <= rho) by (split; [apply Rabs_pos | exact Hr]).
    specialize (Hc a Ha). rewrite <- INR_fact_Z in Hc. cbn [pow]. nra.
  - exact HK.
Qed.

(** E3 of Algorithm E ([exp], [exp2], and the large steps of [exp_m1]). *)
Definition EXP_TERMS := 11%nat.
Definition RHO_E := 543 / 100000.
Definition EXP_K := / 2 ^ 111.

Theorem exp_series r : Rabs r <= RHO_E ->
  Rabs (exp r - 1 - exp_P EXP_TERMS r) <= EXP_K * Rabs (exp_P EXP_TERMS r).
Proof.
  intros Hr. apply (exp_series_gen _ _ RHO_E); [unfold EXP_TERMS; lia | unfold EXP_K; positive | exact Hr |].
  intros a Ha. unfold EXP_TERMS. compute_fact. unfold RHO_E, EXP_K in *. interval_diff.
Qed.

(** The intermediate step of the chapter: the tail is below [1.01 ρ_E^11/12! |r|]. *)
Theorem exp_series_tail r : Rabs r <= RHO_E ->
  Rabs (exp r - 1 - exp_P EXP_TERMS r) <= 101 / 100 * RHO_E ^ EXP_TERMS / INR (fact (S EXP_TERMS)) * Rabs r.
Proof.
  intros Hr. rewrite exp_P_T by (unfold EXP_TERMS; lia).
  replace (exp r - 1 - (exp_T EXP_TERMS r - 1)) with (exp r - exp_T EXP_TERMS r) by ring.
  eapply Rle_trans; [apply exp_T_rem|].
  set (a := Rabs r). assert (Ha : 0 <= a <= RHO_E) by (split; [apply Rabs_pos | exact Hr]).
  assert (H : a ^ EXP_TERMS / IZR (factZ (S EXP_TERMS)) * exp a
              <= 101 / 100 * RHO_E ^ EXP_TERMS / IZR (factZ (S EXP_TERMS))).
  { unfold EXP_TERMS. compute_fact. unfold RHO_E in *. interval with (i_prec 64). }
  rewrite <- INR_fact_Z in H. cbn [pow] in *. nra.
Qed.

(** Step M1 of Algorithm M ([exp_m1] for [|x_h| < 1/2]). *)
Definition EXPM1_TERMS := 13%nat.
Definition RHO_M := / 64.
Definition EXPM1_K := / 2 ^ 114.

Theorem expm1_series r : Rabs r <= RHO_M ->
  Rabs (exp r - 1 - exp_P EXPM1_TERMS r) <= EXPM1_K * Rabs (exp_P EXPM1_TERMS r).
Proof.
  intros Hr. apply (exp_series_gen _ _ RHO_M); [unfold EXPM1_TERMS; lia | unfold EXPM1_K; positive | exact Hr |].
  intros a Ha. unfold EXPM1_TERMS. compute_fact. unfold RHO_M, EXPM1_K in *. interval_diff.
Qed.


(* ------------------------------------------------------------------ *)
(** ** Logarithm *)

Definition ln_Q (N : nat) (z : R) := sum_f_R0 (fun i => (- z) ^ i / INR (i + 2)) (N - 2).
Definition ln_L (N : nat) (z : R) := z - z ^ 2 * ln_Q N z.
Definition ln_S (N : nat) (z : R) := sum_f_R0 (fun i => (-1) ^ i / INR (S i) * z ^ S i) (N - 1).

Lemma ln_L_S N z : (2 <= N)%nat -> ln_L N z = ln_S N z.
Proof.
  intros HN. destruct N as [|[|k]]; [lia|lia|]. clear HN.
  unfold ln_L, ln_Q, ln_S. replace (S (S k) - 2)%nat with k by lia.
  replace (S (S k) - 1)%nat with (S k) by lia.
  induction k as [|k IH].
  - simpl. field.
  - rewrite (tech5 (fun i => (- z) ^ i / INR (i + 2)) k).
    rewrite (tech5 (fun i => (-1) ^ i / INR (S i) * z ^ S i) (S k)).
    assert (E : - (z ^ 2 * ((- z) ^ S k / INR (S k + 2)))
                = (-1) ^ S (S k) / INR (S (S (S k))) * z ^ S (S (S k))).
    { replace (S k + 2)%nat with (S (S (S k))) by lia.
      replace (- z) with ((-1) * z) by ring. rewrite Rpow_mult_distr. cbn [pow].
      field. apply not_0_INR; lia. }
    rewrite Rmult_plus_distr_l, <- E. lra.
Qed.

(** [ln (1 + z) - ln_S N z] has derivative [(-t)^N/(1 + t)]. *)
Lemma ln_S_rem N rho z :
  (1 <= N)%nat -> 0 <= rho < 1 -> Rabs z <= rho ->
  Rabs (ln (1 + z) - ln_S N z) <= / (1 - rho) * Rabs z ^ S N / INR (S N).
Proof.
  intros HN Hrho Hz.
  apply (rem_sym (fun x => ln (1 + x) - ln_S N x) (fun t => (- t) ^ N / (1 + t)) _ rho N z);
    [| | | exact Hz].
  - unfold ln_S. rewrite Rplus_0_r, ln_1.
    rewrite (sum_eq _ (fun _ => 0)); [rewrite sum_cte; ring|].
    intros i _. simpl. ring.
  - intros t Ht. assert (Ht1 : 0 < 1 + t) by (pose proof (Rle_abs (- t)) as Hq; rewrite Rabs_Ropp in Hq; lra).
    apply (is_derive_ext (fun x => minus (ln (1 + x)) (ln_S N x))); [reflexivity|].
    replace ((- t) ^ N / (1 + t))
      with (/ (1 + t) - (sum_f_R0 (fun i => (-1) ^ i / INR (S i) * (INR (S i) * t ^ i)) (N - 1))).
    2: {
         rewrite (sum_eq _ (fun i => (- t) ^ i)).
         2: { intros i _. replace (- t) with ((-1) * t) by ring. rewrite Rpow_mult_distr.
              field. apply not_0_INR; lia. }
         rewrite tech3 by lra. replace (S (N - 1)) with N by lia.
         replace (1 - - t) with (1 + t) by ring. field. lra. }
    apply (is_derive_minus (fun x => ln (1 + x)) (ln_S N)).
    + auto_derive; [lra | field; lra].
    + unfold ln_S. apply (is_derive_sum (fun i x => (-1) ^ i / INR (S i) * x ^ S i)
                                        (fun i t => (-1) ^ i / INR (S i) * (INR (S i) * t ^ i))).
      intros i. apply is_derive_mono.
  - intros t Ht. assert (Ht1 : 1 - rho <= 1 + t) by (pose proof (Rle_abs (- t)) as Hq; rewrite Rabs_Ropp in Hq; lra).
    unfold Rdiv. rewrite Rabs_mult, <- RPow_abs, Rabs_Ropp, Rabs_inv, (Rabs_pos_eq (1 + t)) by lra.
    rewrite Rmult_comm. apply Rmult_le_compat_r; [apply pow_le, Rabs_pos|].
    apply Rinv_le_contravar; lra.
Qed.

(** Step L4 of Algorithm L (and step L′1 of [ln_1p]). *)
Definition LN_TERMS := 20%nat.
Definition ZETA := 218 / 10000.
Definition LN_K := / 2 ^ 114.
(** The factor of the tail bound for [z < 0], where the tail is not alternating. *)
Definition LN_TAIL := / (1 - ZETA).

Lemma zeta_bounds : 0 <= ZETA < 1.
Proof. unfold ZETA; lra. Qed.

(** The chapter's intermediate step, with the factor [1/(1 - ζ)] that the
    case [z < 0] needs (without it the step is false for [z < 0]). *)
Theorem ln_series_tail z : Rabs z <= ZETA ->
  Rabs (ln (1 + z) - ln_L LN_TERMS z) <= LN_TAIL * ZETA ^ LN_TERMS / INR (S LN_TERMS) * Rabs z.
Proof.
  intros Hz. rewrite ln_L_S by (unfold LN_TERMS; lia).
  eapply Rle_trans; [apply (ln_S_rem _ ZETA); [unfold LN_TERMS; lia | apply zeta_bounds | exact Hz]|].
  assert (HK : / (1 - ZETA) <= LN_TAIL) by (unfold LN_TAIL, ZETA; first [apply Rle_refl | interval with (i_prec 64)]).
  set (a := Rabs z). assert (Ha : 0 <= a <= ZETA) by (split; [apply Rabs_pos | exact Hz]).
  assert (0 <= a ^ LN_TERMS <= ZETA ^ LN_TERMS) by (split; [apply pow_le | apply pow_incr]; lra).
  assert (0 < INR (S LN_TERMS)) by (apply lt_0_INR; lia).
  assert (0 < / (1 - ZETA)) by (apply Rinv_0_lt_compat; unfold ZETA; lra).
  cbn [pow]. unfold Rdiv.
  assert (0 < / INR (S LN_TERMS)) by (apply Rinv_0_lt_compat; lra).
  assert (a ^ LN_TERMS * / INR (S LN_TERMS) <= ZETA ^ LN_TERMS * / INR (S LN_TERMS)) by nra.
  assert (0 <= a ^ LN_TERMS * / INR (S LN_TERMS)) by nra.
  replace (/ (1 - ZETA) * (a * a ^ LN_TERMS) * / INR (S LN_TERMS))
    with (/ (1 - ZETA) * (a * (a ^ LN_TERMS * / INR (S LN_TERMS)))) by ring.
  replace (LN_TAIL * ZETA ^ LN_TERMS * / INR (S LN_TERMS) * a)
    with (LN_TAIL * (a * (ZETA ^ LN_TERMS * / INR (S LN_TERMS)))) by ring.
  apply Rmult_le_compat; [lra | apply Rmult_le_pos; lra | exact HK | apply Rmult_le_compat_l; lra].
Qed.

Theorem ln_series z : Rabs z <= ZETA ->
  Rabs (ln (1 + z) - ln_L LN_TERMS z) <= LN_K * Rabs (ln_L LN_TERMS z).
Proof.
  intros Hz. set (a := Rabs z). assert (Ha : 0 <= a <= ZETA) by (split; [apply Rabs_pos | exact Hz]).
  set (k := / (1 - ZETA)).
  apply (rel_to_series _ _ (k * a ^ S LN_TERMS / INR (S LN_TERMS)) (a - k * a ^ 2 / 2)).
  - rewrite ln_L_S by (unfold LN_TERMS; lia). apply ln_S_rem; [unfold LN_TERMS; lia | apply zeta_bounds | exact Hz].
  - (* |ln (1 + z)| >= |z| - k z^2/2, from the case N = 1. *)
    pose proof (ln_S_rem 1 ZETA z (le_n 1) zeta_bounds Hz) as H1.
    assert (E1 : ln_S 1 z = z) by (unfold ln_S; simpl; field). rewrite E1 in H1.
    replace (INR 2) with 2 in H1 by (simpl; ring).
    pose proof (Rabs_triang_inv z (z - ln (1 + z))) as T.
    replace (z - (z - ln (1 + z))) with (ln (1 + z)) in T by ring.
    rewrite Rabs_minus_sym in T. fold k a in H1, T. lra.
  - assert (H : k * a ^ LN_TERMS / INR (S LN_TERMS) * (1 + LN_K) <= LN_K * (1 - k * a / 2)).
    { unfold k, LN_TERMS, LN_K, ZETA in *. simpl INR. interval_diff. }
    cbn [pow]. nra.
  - unfold LN_K; positive.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Arctangent *)

Definition atan_Q (T : nat) (a : R) := sum_f_R0 (fun i => (- a ^ 2) ^ i / INR (2 * i + 3)) (T - 1).
Definition atan_P (T : nat) (a : R) := a - a ^ 3 * atan_Q T a.
Definition atan_S (T : nat) (a : R) := sum_f_R0 (fun i => (-1) ^ i / INR (S (2 * i)) * a ^ S (2 * i)) T.

Lemma atan_P_S T a : (1 <= T)%nat -> atan_P T a = atan_S T a.
Proof.
  intros HT. destruct T as [|k]; [lia|]. clear HT.
  unfold atan_P, atan_Q, atan_S. replace (S k - 1)%nat with k by lia.
  induction k as [|k IH].
  - simpl. field.
  - rewrite (tech5 (fun i => (- a ^ 2) ^ i / INR (2 * i + 3)) k).
    rewrite (tech5 (fun i => (-1) ^ i / INR (S (2 * i)) * a ^ S (2 * i)) (S k)).
    assert (E : - (a ^ 3 * ((- a ^ 2) ^ S k / INR (2 * S k + 3)))
                = (-1) ^ S (S k) / INR (S (2 * S (S k))) * a ^ S (2 * S (S k))).
    { replace (2 * S k + 3)%nat with (S (2 * S (S k))) by lia.
      replace (- a ^ 2) with ((-1) * a ^ 2) by ring. rewrite Rpow_mult_distr, <- pow_mult.
      replace (S (2 * S (S k))) with (3 + 2 * S k)%nat by lia. rewrite pow_add. cbn [pow].
      field. apply not_0_INR; lia. }
    rewrite Rmult_plus_distr_l, <- E. lra.
Qed.

Lemma atan_S_rem T z :
  Rabs (atan z - atan_S T z) <= 1 * Rabs z ^ S (2 * S T) / INR (S (2 * S T)).
Proof.
  apply (rem_sym (fun x => atan x - atan_S T x) (fun t => (- t ^ 2) ^ S T / (1 + t ^ 2)) _ (Rabs z) (2 * S T) z);
    [| | | lra].
  - unfold atan_S. rewrite atan_0.
    rewrite (sum_eq _ (fun _ => 0)); [rewrite sum_cte; ring|].
    intros i _. simpl. ring.
  - intros t _. assert (Ht1 : 0 < 1 + t ^ 2) by (pose proof (pow2_ge_0 t); lra).
    apply (is_derive_ext (fun x => minus (atan x) (atan_S T x))); [reflexivity|].
    replace ((- t ^ 2) ^ S T / (1 + t ^ 2))
      with (/ (1 + t²) - (sum_f_R0 (fun i => (-1) ^ i / INR (S (2 * i)) * (INR (S (2 * i)) * t ^ (2 * i))) T)).
    2: {
         rewrite (sum_eq _ (fun i => (- t ^ 2) ^ i)).
         2: { intros i _. replace (- t ^ 2) with ((-1) * t ^ 2) by ring. rewrite Rpow_mult_distr, <- pow_mult.
              field. apply not_0_INR; lia. }
         rewrite tech3 by (pose proof (pow2_ge_0 t); lra).
         replace (1 - - t ^ 2) with (1 + t ^ 2) by ring. rewrite Rsqr_pow2. field. lra. }
    apply (is_derive_minus atan (atan_S T)); [apply is_derive_atan|].
    unfold atan_S. apply (is_derive_sum (fun i x => (-1) ^ i / INR (S (2 * i)) * x ^ S (2 * i))
                                        (fun i t => (-1) ^ i / INR (S (2 * i)) * (INR (S (2 * i)) * t ^ (2 * i)))).
    intros i. apply is_derive_mono.
  - intros t _. assert (Ht1 : 1 <= 1 + t ^ 2) by (pose proof (pow2_ge_0 t); lra).
    unfold Rdiv. rewrite Rabs_mult, <- RPow_abs, Rabs_Ropp, Rabs_inv, (Rabs_pos_eq (1 + t ^ 2)) by lra.
    rewrite <- RPow_abs, <- pow_mult, Rmult_1_l.
    assert (0 < / (1 + t ^ 2) <= 1) by (split; [apply Rinv_0_lt_compat; lra | rewrite <- Rinv_1; apply Rinv_le_contravar; lra]).
    assert (0 <= Rabs t ^ (2 * S T)) by (apply pow_le, Rabs_pos). nra.
Qed.

(** Step T1 of Algorithm T (and the series of step T2). *)
Definition ATAN_TERMS := 9%nat.
Definition RHO_T := / 64.
Definition ATAN_K := / 2 ^ 120.

Theorem atan_series t : Rabs t <= RHO_T ->
  Rabs (atan t - atan_P ATAN_TERMS t) <= ATAN_K * Rabs (atan t).
Proof.
  intros Ht. set (a := Rabs t). assert (Ha : 0 <= a <= RHO_T) by (split; [apply Rabs_pos | exact Ht]).
  apply (rel_to_value _ _ (1 * a ^ S (2 * S ATAN_TERMS) / INR (S (2 * S ATAN_TERMS))) (a - 1 * a ^ 3 / 3)).
  - rewrite atan_P_S by (unfold ATAN_TERMS; lia). apply atan_S_rem.
  - pose proof (atan_S_rem 0 t) as H1.
    assert (E1 : atan_S 0 t = t) by (unfold atan_S; simpl; field). rewrite E1 in H1.
    change (S (2 * S 0)) with 3%nat in H1. replace (INR 3) with 3 in H1 by (simpl; ring).
    pose proof (Rabs_triang_inv t (t - atan t)) as T.
    replace (t - (t - atan t)) with (atan t) in T by ring.
    rewrite Rabs_minus_sym in T. fold a in H1, T. lra.
  - assert (H : a ^ (2 * S ATAN_TERMS) / INR (S (2 * S ATAN_TERMS)) <= ATAN_K * (1 - a ^ 2 / 3)).
    { unfold ATAN_TERMS, ATAN_K, RHO_T in *. simpl INR. simpl Nat.mul. interval_diff. }
    cbn [pow] in *. nra.
  - unfold ATAN_K; positive.
Qed.


(* ------------------------------------------------------------------ *)
(** ** Sine *)

Definition sin_Q (T : nat) (r : R) := sum_f_R0 (fun i => (- r ^ 2) ^ i / INR (fact (2 * i + 3))) (T - 1).
Definition sin_P (T : nat) (r : R) := r - r ^ 3 * sin_Q T r.

Lemma sin_P_approx T r : (1 <= T)%nat -> sin_P T r = sin_approx r T.
Proof.
  intros HT. destruct T as [|k]; [lia|]. clear HT.
  unfold sin_P, sin_Q, sin_approx. replace (S k - 1)%nat with k by lia.
  induction k as [|k IH].
  - unfold sin_term. simpl. field.
  - rewrite (tech5 (fun i => (- r ^ 2) ^ i / INR (fact (2 * i + 3))) k).
    rewrite (tech5 (sin_term r) (S k)).
    assert (E : - (r ^ 3 * ((- r ^ 2) ^ S k / INR (fact (2 * S k + 3)))) = sin_term r (S (S k))).
    { unfold sin_term. replace (2 * S k + 3)%nat with (2 * S (S k) + 1)%nat by lia.
      replace (- r ^ 2) with ((-1) * r ^ 2) by ring. rewrite Rpow_mult_distr, <- pow_mult.
      replace (2 * S (S k) + 1)%nat with (3 + 2 * S k)%nat at 2 by lia. rewrite pow_add. cbn [pow].
      field. apply INR_fact_neq_0. }
    rewrite Rmult_plus_distr_l, <- E. lra.
Qed.

Lemma sin_term_opp a i : sin_term (- a) i = - sin_term a i.
Proof.
  unfold sin_term. rewrite !pow_add, !pow_mult.
  replace ((- a) ^ 2) with (a ^ 2) by (cbn [pow]; ring). replace ((- a) ^ 1) with (- (a ^ 1)) by (cbn [pow]; ring). field. apply INR_fact_neq_0.
Qed.

Lemma sin_approx_opp a T : sin_approx (- a) T = - sin_approx a T.
Proof.
  unfold sin_approx. induction T as [|T IH]; [apply sin_term_opp|].
  rewrite !tech5, IH, sin_term_opp. ring.
Qed.

(** The alternating bounds of the standard library ([sin_bound]). *)
Lemma sin_rem_pos T a : (1 <= T)%nat -> 0 <= a <= PI ->
  Rabs (sin a - sin_approx a T) <= a ^ (2 * S T + 1) / INR (fact (2 * S T + 1)).
Proof.
  intros HT Ha.
  assert (Ht : Rabs (sin_term a (S T)) = a ^ (2 * S T + 1) / INR (fact (2 * S T + 1))).
  { unfold sin_term. rewrite Rabs_mult, pow_1_abs, Rmult_1_l, Rabs_pos_eq; [reflexivity|].
    unfold Rdiv. apply Rmult_le_pos; [apply pow_le; lra | apply Rlt_le, Rinv_0_lt_compat, fact_pos]. }
  assert (Hs : sin_approx a (S T) = sin_approx a T + sin_term a (S T)) by (unfold sin_approx; apply tech5).
  rewrite <- Ht. pose proof (Rle_abs (sin_term a (S T))). pose proof (Rle_abs (- sin_term a (S T))) as Hm.
  rewrite Rabs_Ropp in Hm. destruct Ha as [Ha0 HaP].
  destruct (Nat.Even_or_Odd T) as [[n Hn]|[n Hn]].
  - pose proof (sin_bound a (n - 1) Ha0 HaP) as B1. pose proof (sin_bound a n Ha0 HaP) as B2.
    replace (2 * (n - 1 + 1))%nat with T in B1 by lia. replace (2 * n + 1)%nat with (S T) in B2 by lia.
    apply Rabs_le. lra.
  - pose proof (sin_bound a n Ha0 HaP) as B.
    replace (2 * n + 1)%nat with T in B by lia. replace (2 * (n + 1))%nat with (S T) in B by lia.
    apply Rabs_le. lra.
Qed.

Lemma sin_series_gen T K rho r :
  (1 <= T)%nat -> 0 <= K -> rho <= PI -> Rabs r <= rho ->
  (forall a, 0 <= a <= rho ->
     a ^ (2 * S T) / IZR (factZ (2 * S T + 1)) <= K * (1 - a ^ 2 / 6)) ->
  Rabs (sin r - sin_P T r) <= K * Rabs (sin r).
Proof.
  intros HT HK HP Hr Hc. set (a := Rabs r). assert (Ha : 0 <= a <= rho) by (split; [apply Rabs_pos | exact Hr]).
  apply (rel_to_value _ _ (a ^ (2 * S T + 1) / INR (fact (2 * S T + 1))) (a - a ^ 3 / 6)); [| | | exact HK].
  - rewrite sin_P_approx by exact HT. destruct (Rle_or_lt 0 r) as [Hp|Hn].
    + unfold a. rewrite (Rabs_pos_eq r Hp) in *. apply sin_rem_pos; [exact HT | lra].
    + replace (sin r - sin_approx r T) with (- (sin (- r) - sin_approx (- r) T))
        by (rewrite sin_neg, sin_approx_opp; ring).
      rewrite Rabs_Ropp. unfold a. rewrite (Rabs_left r Hn) in *. apply sin_rem_pos; [exact HT | lra].
  - assert (Hsa : a - a ^ 3 / 6 <= sin a).
    { pose proof (sin_bound a 0 (proj1 Ha) ltac:(lra)) as [B _].
      replace (sin_approx a (2 * 0 + 1)) with (a - a ^ 3 / 6) in B
        by (unfold sin_approx, sin_term; simpl; field). exact B. }
    assert (sin a <= Rabs (sin r)).
    { unfold a. destruct (Rle_or_lt 0 r) as [Hp|Hn].
      - rewrite (Rabs_pos_eq r Hp). apply Rle_abs.
      - rewrite (Rabs_left r Hn), sin_neg. rewrite <- Rabs_Ropp. apply Rle_abs. }
    lra.
  - specialize (Hc a Ha). rewrite <- INR_fact_Z in Hc.
    replace (2 * S T + 1)%nat with (S (2 * S T)) by lia. cbn [pow] in *.
    replace (2 * S T + 1)%nat with (S (2 * S T)) in Hc by lia. nra.
Qed.

(** The sine kernel of step S2 of Algorithm K. *)
Definition SIN_TERMS := 14%nat.
Definition RHO_S := 7854 / 10000.
Definition SIN_K := / 2 ^ 122.

Theorem sin_series r : Rabs r <= RHO_S ->
  Rabs (sin r - sin_P SIN_TERMS r) <= SIN_K * Rabs (sin r).
Proof.
  intros Hr. apply (sin_series_gen _ _ RHO_S);
    [unfold SIN_TERMS; lia | unfold SIN_K; positive
    | unfold RHO_S; interval with (i_prec 64) | exact Hr |].
  intros a Ha. unfold SIN_TERMS. compute_fact. simpl Nat.mul. unfold RHO_S, SIN_K in *. interval_diff.
Qed.

(** The first omitted term bounds the remainder (the chapter's wording). *)
Theorem sin_series_term r : Rabs r <= RHO_S ->
  Rabs (sin r - sin_P SIN_TERMS r) <= Rabs r ^ (2 * S SIN_TERMS + 1) / INR (fact (2 * S SIN_TERMS + 1)).
Proof.
  intros Hr. rewrite sin_P_approx by (unfold SIN_TERMS; lia).
  assert (HP : RHO_S <= PI) by (unfold RHO_S; interval with (i_prec 64)).
  destruct (Rle_or_lt 0 r) as [Hp|Hn].
  - rewrite (Rabs_pos_eq r Hp) in *. apply sin_rem_pos; [unfold SIN_TERMS; lia | lra].
  - replace (sin r - sin_approx r SIN_TERMS) with (- (sin (- r) - sin_approx (- r) SIN_TERMS))
      by (rewrite sin_neg, sin_approx_opp; ring).
    rewrite Rabs_Ropp. rewrite (Rabs_left r Hn) in *. apply sin_rem_pos; [unfold SIN_TERMS; lia | lra].
Qed.

(** [sin (r/2)] in the cosine kernel of step S2: 11 terms, [|h| <= π/8]. *)
Definition SIN_HALF_TERMS := 11%nat.
Definition RHO_H := 3927 / 10000.
Definition SIN_HALF_K := / 1000 * / 2 ^ 106.

Theorem sin_half_series h : Rabs h <= RHO_H ->
  Rabs (sin h - sin_P SIN_HALF_TERMS h) <= SIN_HALF_K * Rabs (sin h).
Proof.
  intros Hh. apply (sin_series_gen _ _ RHO_H);
    [unfold SIN_HALF_TERMS; lia
    | unfold SIN_HALF_K; positive
    | unfold RHO_H; interval with (i_prec 64) | exact Hh |].
  intros a Ha. unfold SIN_HALF_TERMS. compute_fact. simpl Nat.mul. unfold RHO_H, SIN_HALF_K in *. interval_diff.
Qed.


Print Assumptions exp_series.
Print Assumptions exp_series_tail.
Print Assumptions expm1_series.
Print Assumptions ln_series.
Print Assumptions ln_series_tail.
Print Assumptions sin_series.
Print Assumptions sin_series_term.
Print Assumptions sin_half_series.
Print Assumptions atan_series.
