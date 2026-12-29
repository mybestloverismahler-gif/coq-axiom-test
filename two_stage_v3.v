(* two_stage_v3.v 2026-12-29 : sharper remainder bound for the two-stage RC.
   (v2 failed at one tactic in the final theorem; only that part is changed.)
   v1 (energy) gives Kc = sqrt((Ca/Cb) x^2 + y^2), huge when Ca >> Cb.
   Here a comparison argument with h = (Ra(Ca+Cb), T) gives
   Km = max(|x| T / (Ra(Ca+Cb)), |y|), and the bound uses min(Kc, Km).
   Same node laws (assumed), same decay time T.  Math only. *)
Require Import Reals Lra Field.
Require asset_v1.
Require Import two_stage_v1.
Local Open Scope R_scope.

(* positivity and "<> 0" for polynomials of positive parts *)
Ltac pos := repeat first [ apply Rplus_lt_0_compat | apply Rmult_lt_0_compat ]; lra.
Ltac nzp := repeat split; repeat apply Rmult_integral_contrapositive_currified;
  apply Rgt_not_eq; unfold Rgt; pos.

Lemma d_opp : forall f x l, derivable_pt_lim f x l ->
  derivable_pt_lim (fun y => - f y) x (- l).
Proof. intros f x l H. exact (derivable_pt_lim_opp f x l H). Qed.

(* positive part *)
Definition pp (x : R) := Rmax x 0.
Lemma pp_neg : forall x, x <= 0 -> pp x = 0.
Proof. intros x H. unfold pp. apply Rmax_right. exact H. Qed.
Lemma pp_pos : forall x, 0 <= x -> pp x = x.
Proof. intros x H. unfold pp. apply Rmax_left. exact H. Qed.
Lemma pp_ge0 : forall x, 0 <= pp x.
Proof. intro x. unfold pp. apply Rmax_r. Qed.
Lemma pp_ge : forall x, x <= pp x.
Proof. intro x. unfold pp. apply Rmax_l. Qed.
Lemma pp_self : forall x, pp x * x = pp x * pp x.
Proof.
  intro x. destruct (Rle_dec x 0) as [H | H].
  - rewrite (pp_neg x H). ring.
  - rewrite pp_pos by lra. reflexivity.
Qed.
Lemma pp_mono : forall x y, 0 <= (pp x - pp y) * (x - y).
Proof.
  intros x y.
  destruct (Rle_dec x 0) as [Hx | Hx]; destruct (Rle_dec y 0) as [Hy | Hy].
  - rewrite (pp_neg x Hx), (pp_neg y Hy). replace ((0 - 0) * (x - y)) with 0 by ring. lra.
  - rewrite (pp_neg x Hx), (pp_pos y) by lra.
    replace ((0 - y) * (x - y)) with (y * (y - x)) by ring. apply Rmult_le_pos; lra.
  - rewrite (pp_neg y Hy), (pp_pos x) by lra.
    replace ((x - 0) * (x - y)) with (x * (x - y)) by ring. apply Rmult_le_pos; lra.
  - rewrite (pp_pos x), (pp_pos y) by lra. apply sq0.
Qed.
Lemma pp_quad : forall x h,
  0 <= pp (x + h) * pp (x + h) - pp x * pp x - 2 * pp x * h <= h * h.
Proof.
  intros x h.
  destruct (Rle_dec x 0) as [Hx | Hx]; destruct (Rle_dec (x + h) 0) as [Hy | Hy].
  - rewrite (pp_neg x Hx), (pp_neg (x + h) Hy).
    pose proof (sq0 h). split; lra.
  - rewrite (pp_neg x Hx), (pp_pos (x + h)) by lra.
    replace ((x + h) * (x + h) - 0 * 0 - 2 * 0 * h) with ((x + h) * (x + h)) by ring.
    split; [apply sq0 |]. apply Rmult_le_compat; lra.
  - rewrite (pp_neg (x + h) Hy), (pp_pos x) by lra.
    replace (0 * 0 - x * x - 2 * x * h) with (x * (- x - 2 * h)) by ring.
    split.
    + apply Rmult_le_pos; lra.
    + pose proof (sq0 (x + h)) as Sq.
      replace (h * h) with (x * (- x - 2 * h) + (x + h) * (x + h)) by ring. lra.
  - rewrite (pp_pos x), (pp_pos (x + h)) by lra.
    replace ((x + h) * (x + h) - x * x - 2 * x * h) with (h * h) by ring.
    split; [apply sq0 | apply Rle_refl].
Qed.
Lemma d_pp2 : forall x, derivable_pt_lim (fun y => pp y * pp y) x (2 * pp x).
Proof.
  intros x eps He. exists (mkposreal eps He). intros h Hh Hlt. simpl in Hlt. cbv beta.
  pose proof (pp_quad x h) as [Q0 Q1].
  set (D := pp (x + h) * pp (x + h) - pp x * pp x - 2 * pp x * h) in *.
  replace ((pp (x + h) * pp (x + h) - pp x * pp x) / h - 2 * pp x) with (D / h)
    by (unfold D; field; exact Hh).
  apply Rle_lt_trans with (Rabs h); [| exact Hlt].
  apply Rmult_le_reg_r with (Rabs h); [apply Rabs_pos_lt; exact Hh |].
  rewrite <- !Rabs_mult.
  replace (D / h * h) with D by (field; exact Hh).
  rewrite (Rabs_pos_eq D Q0), (Rabs_pos_eq (h * h) (sq0 h)). exact Q1.
Qed.

Section Sharp.
Variables Ra Rb Ca Cb : R.
Hypotheses (HRa : 0 < Ra) (HRb : 0 < Rb) (HCa : 0 < Ca) (HCb : 0 < Cb).

Notation T := (T_e Ra Rb Ca Cb).
Notation sol := (solves Ra Rb Ca Cb).
Definition h1 := Ra * (Ca + Cb).
Definition dec (t : R) := exp (- / T * t).

Lemma T_gt : 0 < T.
Proof. unfold T_e. apply Rplus_lt_0_compat; apply Rmult_lt_0_compat; lra. Qed.
Lemma h1_gt : 0 < h1.
Proof. unfold h1. apply Rmult_lt_0_compat; lra. Qed.
Lemma h1_le : h1 <= T.
Proof.
  unfold h1, T_e.
  assert (0 < Rb * Cb) by (apply Rmult_lt_0_compat; lra). lra.
Qed.

Lemma upper : forall w1 w2 K, sol (fun _ => 0) w1 w2 -> 0 <= K ->
  w1 0 <= K * h1 -> w2 0 <= K * T ->
  forall t, 0 <= t -> w1 t <= K * h1 * dec t /\ w2 t <= K * T * dec t.
Proof.
  intros w1 w2 K H HK I1 I2 t Ht.
  pose proof T_gt as TP.
  set (z1 := fun s => w1 s - K * h1 * dec s).
  set (z2 := fun s => w2 s - K * T * dec s).
  set (F := fun s => Ca * (pp (z1 s) * pp (z1 s)) + Cb * (pp (z2 s) * pp (z2 s))).
  set (d1 := fun s => (0 - w1 s) / (Ra * Ca) - (w1 s - w2 s) / (Rb * Ca)
                      - K * h1 * (dec s * - / T)).
  set (d2 := fun s => (w1 s - w2 s) / (Rb * Cb) - K * T * (dec s * - / T)).
  set (F' := fun s => Ca * (2 * pp (z1 s) * d1 s) + Cb * (2 * pp (z2 s) * d2 s)).
  assert (DF : forall s, derivable_pt_lim F s (F' s)).
  { intro s. destruct (H s) as [A B].
    assert (Dx : derivable_pt_lim dec s (dec s * - / T)) by (unfold dec; apply d_exp).
    assert (D1 : derivable_pt_lim z1 s (d1 s)).
    { unfold z1, d1.
      apply (d_minus w1 (fun s => K * h1 * dec s));
        [exact A | apply (d_scal (K * h1) dec); exact Dx]. }
    assert (D2 : derivable_pt_lim z2 s (d2 s)).
    { unfold z2, d2.
      apply (d_minus w2 (fun s => K * T * dec s));
        [exact B | apply (d_scal (K * T) dec); exact Dx]. }
    unfold F, F'.
    apply (d_plus (fun s => Ca * (pp (z1 s) * pp (z1 s)))
                  (fun s => Cb * (pp (z2 s) * pp (z2 s)))).
    - apply (d_scal Ca (fun s => pp (z1 s) * pp (z1 s))).
      exact (derivable_pt_lim_comp z1 (fun y => pp y * pp y) s _ _ D1 (d_pp2 (z1 s))).
    - apply (d_scal Cb (fun s => pp (z2 s) * pp (z2 s))).
      exact (derivable_pt_lim_comp z2 (fun y => pp y * pp y) s _ _ D2 (d_pp2 (z2 s))). }
  assert (NP : forall s, F' s <= 0).
  { intro s.
    assert (Xp : 0 < dec s) by (unfold dec; apply exp_pos).
    set (p1 := pp (z1 s)). set (p2' := pp (z2 s)).
    set (g := K * dec s * (Ca * (1 - h1 / T))).
    assert (E : F' s = - 2 * (p1 * z1 s / Ra) - 2 * ((p1 - p2') * (z1 s - z2 s) / Rb)
                       - 2 * (g * p1)).
    { unfold F', d1, d2, g, p1, p2', z1, z2, h1.
      generalize (pp (w1 s - K * (Ra * (Ca + Cb)) * dec s)).
      generalize (pp (w2 s - K * T * dec s)).
      intros q2 q1. unfold T_e. field; nzp. }
    assert (A : 0 <= p1 * z1 s / Ra).
    { unfold p1. rewrite pp_self. unfold Rdiv. apply Rmult_le_pos;
        [apply sq0 | left; apply Rinv_0_lt_compat; lra]. }
    assert (B : 0 <= (p1 - p2') * (z1 s - z2 s) / Rb).
    { unfold Rdiv. apply Rmult_le_pos;
        [apply pp_mono | left; apply Rinv_0_lt_compat; lra]. }
    assert (G : 0 <= g * p1).
    { apply Rmult_le_pos; [| apply pp_ge0]. unfold g.
      apply Rmult_le_pos; [apply Rmult_le_pos; lra |].
      apply Rmult_le_pos; [lra |].
      assert (h1 / T <= 1).
      { apply Rmult_le_reg_r with T; [exact TP |].
        unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l
          by (apply Rgt_not_eq; exact TP).
        apply h1_le. }
      lra. }
    lra. }
  assert (X0 : dec 0 = 1) by (unfold dec; rewrite Rmult_0_r; apply exp_0).
  assert (F0 : F 0 = 0).
  { unfold F, z1, z2. rewrite X0, !Rmult_1_r.
    rewrite (pp_neg (w1 0 - K * h1)) by lra.
    rewrite (pp_neg (w2 0 - K * T)) by lra. ring. }
  assert (Ft : F t <= 0).
  { destruct Ht as [Hlt | Heq].
    - destruct (MVT_cor2 F F' 0 t Hlt (fun c _ => DF c)) as [c [E _]].
      assert (F' c * (t - 0) <= 0) by (apply np; [apply NP | lra]).
      lra.
    - rewrite <- Heq. rewrite F0. apply Rle_refl. }
  unfold F in Ft.
  assert (P1 : 0 <= Ca * (pp (z1 t) * pp (z1 t))) by (apply Rmult_le_pos; [lra | apply sq0]).
  assert (P2 : 0 <= Cb * (pp (z2 t) * pp (z2 t))) by (apply Rmult_le_pos; [lra | apply sq0]).
  assert (Z1 : pp (z1 t) = 0) by (apply (sq_zero Ca); [exact HCa | lra]).
  assert (Z2 : pp (z2 t) = 0) by (apply (sq_zero Cb); [exact HCb | lra]).
  pose proof (pp_ge (z1 t)) as G1. pose proof (pp_ge (z2 t)) as G2.
  rewrite Z1 in G1. rewrite Z2 in G2. unfold z1 in G1. unfold z2 in G2.
  split; lra.
Qed.

Lemma neg_solves : forall w1 w2, sol (fun _ => 0) w1 w2 ->
  sol (fun _ => 0) (fun t => - w1 t) (fun t => - w2 t).
Proof.
  intros w1 w2 H t. destruct (H t) as [A B]. split.
  - eapply d_eq; [apply (d_opp w1); exact A |]. cbv beta. field; nz.
  - eapply d_eq; [apply (d_opp w2); exact B |]. cbv beta. field; nz.
Qed.

Definition Km (x y : R) := Rmax (Rabs x * T / h1) (Rabs y).

Lemma comp_bound : forall w1 w2, sol (fun _ => 0) w1 w2 -> forall t, 0 <= t ->
  Rabs (w2 t) <= Km (w1 0) (w2 0) * dec t.
Proof.
  intros w1 w2 H t Ht. pose proof T_gt as TP. pose proof h1_gt as HP.
  set (M := Km (w1 0) (w2 0)). set (K := M / T).
  assert (M1 : Rabs (w1 0) * T / h1 <= M) by (unfold M, Km; apply Rmax_l).
  assert (M2 : Rabs (w2 0) <= M) by (unfold M, Km; apply Rmax_r).
  assert (KT : K * T = M) by (unfold K; field; apply Rgt_not_eq; exact TP).
  assert (HK : 0 <= K).
  { unfold K, Rdiv. apply Rmult_le_pos;
      [| left; apply Rinv_0_lt_compat; exact TP].
    apply Rle_trans with (2 := M2). apply Rabs_pos. }
  assert (I1 : Rabs (w1 0) <= K * h1).
  { apply Rmult_le_reg_r with (T / h1).
    - unfold Rdiv. apply Rmult_lt_0_compat; [exact TP | apply Rinv_0_lt_compat; exact HP].
    - replace (K * h1 * (T / h1)) with (K * T) by (field; apply Rgt_not_eq; exact HP).
      replace (Rabs (w1 0) * (T / h1)) with (Rabs (w1 0) * T / h1)
        by (unfold Rdiv; ring).
      rewrite KT. exact M1. }
  assert (I2 : Rabs (w2 0) <= K * T) by (rewrite KT; exact M2).
  pose proof (Rle_abs (w1 0)) as a1. pose proof (Rle_abs (w2 0)) as a2.
  pose proof (Rle_abs (- w1 0)) as b1. pose proof (Rle_abs (- w2 0)) as b2.
  rewrite Rabs_Ropp in b1, b2.
  assert (I3 : w1 0 <= K * h1) by lra.
  assert (I4 : w2 0 <= K * T) by lra.
  assert (I5 : - w1 0 <= K * h1) by lra.
  assert (I6 : - w2 0 <= K * T) by lra.
  destruct (upper w1 w2 K H HK I3 I4 t Ht) as [_ U].
  destruct (upper (fun s => - w1 s) (fun s => - w2 s) K (neg_solves w1 w2 H) HK
              I5 I6 t Ht) as [_ L].
  cbv beta in L. rewrite KT in U, L.
  apply Rabs_le. split; lra.
Qed.

Definition Kn (om P Q U0 x0 y0 : R) :=
  Rmin (Kc Ra Rb Ca Cb om P Q U0 x0 y0)
       (Km (x0 - vss1 Ra Rb Ca Cb om P Q U0 0) (y0 - vss2 Ra Rb Ca Cb om P Q U0 0)).

Theorem sharp_bound : forall om P Q U0 v1 v2,
  sol (uin om P Q U0) v1 v2 -> forall t, 0 <= t ->
  Rabs (v2 t - vss2 Ra Rb Ca Cb om P Q U0 t) <= Kn om P Q U0 (v1 0) (v2 0) * exp (- t / T).
Proof.
  intros om P Q U0 v1 v2 H t Ht.
  assert (B1 : Rabs (v2 t - vss2 Ra Rb Ca Cb om P Q U0 t)
               <= Kc Ra Rb Ca Cb om P Q U0 (v1 0) (v2 0) * exp (- t / T)).
  { eapply transient_bound; eassumption. }
  assert (Ss : sol (uin om P Q U0) (vss1 Ra Rb Ca Cb om P Q U0) (vss2 Ra Rb Ca Cb om P Q U0)).
  { eapply steady_solves; eassumption. }
  assert (D : sol (fun _ => 0) (fun s => v1 s - vss1 Ra Rb Ca Cb om P Q U0 s)
                               (fun s => v2 s - vss2 Ra Rb Ca Cb om P Q U0 s)).
  { eapply diff_solves; eassumption. }
  pose proof (comp_bound _ _ D t Ht) as B2. cbv beta in B2.
  replace (dec t) with (exp (- t / T)) in B2
    by (unfold dec; f_equal; unfold Rdiv; ring).
  unfold Kn. unfold Rmin.
  destruct (Rle_dec _ _); [exact B1 | exact B2].
Qed.

(* the closed circuit in one statement *)
Theorem two_stage_closed2 : forall om P Q U0 x0 y0,
  (exists v1 v2, sol (uin om P Q U0) v1 v2 /\ v1 0 = x0 /\ v2 0 = y0) /\
  (forall v1 v2 z1 z2, sol (uin om P Q U0) v1 v2 -> sol (uin om P Q U0) z1 z2 ->
     v1 0 = z1 0 -> v2 0 = z2 0 -> forall t, 0 <= t -> v1 t = z1 t /\ v2 t = z2 t) /\
  (forall v1 v2, sol (uin om P Q U0) v1 v2 -> v1 0 = x0 -> v2 0 = y0 ->
     forall t, 0 <= t ->
       Rabs (v2 t - vss2 Ra Rb Ca Cb om P Q U0 t) <= Kn om P Q U0 x0 y0 * exp (- t / T) /\
       (forall e, 0 < e -> T * ln (Kn om P Q U0 x0 y0 / e) <= t ->
          Rabs (v2 t - vss2 Ra Rb Ca Cb om P Q U0 t) <= e)) /\
  (asset_v1.vr (asset_v1.run (rc2 Ra Rb Ca Cb om)
      (asset_v1.S4 (p2 Ra Rb Ca Cb om P Q) (- q2 Ra Rb Ca Cb om P Q) 0 0)) = P /\
   asset_v1.vi (asset_v1.run (rc2 Ra Rb Ca Cb om)
      (asset_v1.S4 (p2 Ra Rb Ca Cb om P Q) (- q2 Ra Rb Ca Cb om P Q) 0 0)) = - Q) /\
  asset_v1.vi (asset_v1.run (rc2 Ra Rb Ca Cb om) asset_v1.open_end) = om * T.
Proof.
  intros om P Q U0 x0 y0.
  split; [eapply exists_solution; eassumption |].
  split.
  { (* uniqueness: the difference solves the zero-input circuit, apply [upper] with K = 0 *)
    intros v1 v2 z1 z2 H G E1 E2 t Ht.
    assert (D : sol (fun _ => 0) (fun s => v1 s - z1 s) (fun s => v2 s - z2 s)).
    { eapply diff_solves; eassumption. }
    assert (Z : 0 <= 0) by apply Rle_refl.
    assert (I1 : v1 0 - z1 0 <= 0 * h1) by lra.
    assert (I2 : v2 0 - z2 0 <= 0 * T) by lra.
    assert (I3 : - (v1 0 - z1 0) <= 0 * h1) by lra.
    assert (I4 : - (v2 0 - z2 0) <= 0 * T) by lra.
    destruct (upper _ _ 0 D Z I1 I2 t Ht) as [U1 U2].
    destruct (upper _ _ 0 (neg_solves _ _ D) Z I3 I4 t Ht) as [L1 L2].
    cbv beta in U1, U2, L1, L2.
    split; lra. }
  split.
  - intros v1 v2 H E1 E2 t Ht.
    assert (B : Rabs (v2 t - vss2 Ra Rb Ca Cb om P Q U0 t)
                <= Kn om P Q U0 x0 y0 * exp (- t / T)).
    { rewrite <- E1, <- E2. apply sharp_bound; assumption. }
    split; [exact B |].
    intros e He Hw. apply Rle_trans with (1 := B).
    first [ eapply wait_time; eassumption
          | exact (wait_time Ra Rb Ca Cb HRa HRb HCa HCb _ e t He Hw) ].
  - split.
    + first [ solve [ eapply steady_is_ladder; eassumption ]
            | solve [ apply steady_is_ladder; assumption ]
            | exact (steady_is_ladder Ra Rb Ca Cb HRa HRb HCa HCb om P Q) ].
    + first [ solve [ apply T_from_ladder ]
            | solve [ eapply T_from_ladder; eassumption ] ].
Qed.

End Sharp.

Print Assumptions two_stage_closed2.
