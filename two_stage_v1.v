(* two_stage_v1.v 2026-12-29 : two-stage RC closed in time, input to output.
   Input  U0 + P cos(om t) + Q sin(om t), any initial voltages.
   Output v2(t) = steady wave + remainder; the remainder is bounded by
   K exp(-t / T), T = Ra(Ca+Cb) + Rb Cb.  The steady wave is the one of the
   ladder operator asset_v1.run (two stages).
   Math only: the node laws in [solves] are modelling assumptions. *)
Require Import Reals Lra List Field.
Require asset_v1.
Import ListNotations.
Local Open Scope R_scope.

(* side conditions "something <> 0" *)
Ltac nz1 := first [ assumption | apply Rgt_not_eq; lra ].
Ltac nz := repeat split;
  first [ nz1 | repeat apply Rmult_integral_contrapositive_currified; nz1 ].

(* derivative tools *)
Lemma d_eq : forall f x l l', derivable_pt_lim f x l -> l = l' -> derivable_pt_lim f x l'.
Proof. intros f x l l' H E. rewrite <- E. exact H. Qed.
Lemma d_plus : forall f g x lf lg,
  derivable_pt_lim f x lf -> derivable_pt_lim g x lg ->
  derivable_pt_lim (fun t => f t + g t) x (lf + lg).
Proof. intros f g x lf lg Hf Hg. exact (derivable_pt_lim_plus f g x lf lg Hf Hg). Qed.
Lemma d_minus : forall f g x lf lg,
  derivable_pt_lim f x lf -> derivable_pt_lim g x lg ->
  derivable_pt_lim (fun t => f t - g t) x (lf - lg).
Proof. intros f g x lf lg Hf Hg. exact (derivable_pt_lim_minus f g x lf lg Hf Hg). Qed.
Lemma d_mult : forall f g x lf lg,
  derivable_pt_lim f x lf -> derivable_pt_lim g x lg ->
  derivable_pt_lim (fun t => f t * g t) x (lf * g x + f x * lg).
Proof. intros f g x lf lg Hf Hg. exact (derivable_pt_lim_mult f g x lf lg Hf Hg). Qed.
Lemma d_const : forall k x, derivable_pt_lim (fun _ => k) x 0.
Proof. intros k x. exact (derivable_pt_lim_const k x). Qed.
Lemma d_scal : forall k f x lf, derivable_pt_lim f x lf ->
  derivable_pt_lim (fun t => k * f t) x (k * lf).
Proof.
  intros k f x lf H. apply d_eq with (0 * f x + k * lf).
  - apply (d_mult (fun _ => k) f x 0 lf); [apply d_const | exact H].
  - ring.
Qed.
Lemma d_lin : forall k x, derivable_pt_lim (fun t => k * t) x k.
Proof.
  intros k x. apply d_eq with (k * 1).
  - apply (d_scal k (fun t => t) x 1). exact (derivable_pt_lim_id x).
  - ring.
Qed.
Lemma d_exp : forall k x, derivable_pt_lim (fun t => exp (k * t)) x (exp (k * x) * k).
Proof.
  intros k x.
  exact (derivable_pt_lim_comp (fun t => k * t) exp x k (exp (k * x))
           (d_lin k x) (derivable_pt_lim_exp (k * x))).
Qed.
Lemma d_cos : forall k x, derivable_pt_lim (fun t => cos (k * t)) x (- sin (k * x) * k).
Proof.
  intros k x.
  exact (derivable_pt_lim_comp (fun t => k * t) cos x k (- sin (k * x))
           (d_lin k x) (derivable_pt_lim_cos (k * x))).
Qed.
Lemma d_sin : forall k x, derivable_pt_lim (fun t => sin (k * t)) x (cos (k * x) * k).
Proof.
  intros k x.
  exact (derivable_pt_lim_comp (fun t => k * t) sin x k (cos (k * x))
           (d_lin k x) (derivable_pt_lim_sin (k * x))).
Qed.
Lemma d_wave : forall k0 p q w t,
  derivable_pt_lim (fun t => k0 + p * cos (w * t) + q * sin (w * t)) t
                   (q * w * cos (w * t) - p * w * sin (w * t)).
Proof.
  intros k0 p q w t.
  apply d_eq with (0 + p * (- sin (w * t) * w) + q * (cos (w * t) * w)).
  - apply (d_plus (fun t => k0 + p * cos (w * t)) (fun t => q * sin (w * t))).
    + apply (d_plus (fun _ => k0) (fun t => p * cos (w * t))).
      * apply d_const.
      * apply (d_scal p (fun t => cos (w * t))). apply d_cos.
    + apply (d_scal q (fun t => sin (w * t))). apply d_sin.
  - ring.
Qed.
Lemma d_2exp : forall A p B r t,
  derivable_pt_lim (fun t => A * exp (p * t) + B * exp (r * t)) t
                   (A * (exp (p * t) * p) + B * (exp (r * t) * r)).
Proof.
  intros A p B r t.
  apply (d_plus (fun t => A * exp (p * t)) (fun t => B * exp (r * t))).
  - apply (d_scal A (fun t => exp (p * t))). apply d_exp.
  - apply (d_scal B (fun t => exp (r * t))). apply d_exp.
Qed.

Lemma sq0 : forall x, 0 <= x * x.
Proof. intro x. exact (Rle_0_sqr x). Qed.
Lemma np : forall x y, x <= 0 -> 0 <= y -> x * y <= 0.
Proof. intros x y Hx Hy. rewrite <- (Rmult_0_l y). apply Rmult_le_compat_r; assumption. Qed.
Lemma sq_zero : forall k x, 0 < k -> k * (x * x) <= 0 -> x = 0.
Proof.
  intros k x Hk H. destruct (Req_dec x 0) as [E | E]; [exact E |]. exfalso.
  assert (0 < k * (x * x)).
  { apply Rmult_lt_0_compat; [exact Hk | exact (Rsqr_pos_lt x E)]. }
  lra.
Qed.
Lemma solve2 : forall x y K P Q, x * x + y * y <> 0 ->
  x * (K * (P * x - Q * y) / (x * x + y * y))
  + y * (K * (P * y + Q * x) / (x * x + y * y)) = K * P /\
  y * (K * (P * x - Q * y) / (x * x + y * y))
  - x * (K * (P * y + Q * x) / (x * x + y * y)) = - (K * Q).
Proof.
  intros x y K P Q H. split.
  - transitivity (K * P * ((x * x + y * y) * / (x * x + y * y))).
    + unfold Rdiv. ring.
    + rewrite Rinv_r by exact H. ring.
  - transitivity (- (K * Q) * ((x * x + y * y) * / (x * x + y * y))).
    + unfold Rdiv. ring.
    + rewrite Rinv_r by exact H. ring.
Qed.

Section Circuit.
Variables Ra Rb Ca Cb : R.
Hypotheses (HRa : 0 < Ra) (HRb : 0 < Rb) (HCa : 0 < Ca) (HCb : 0 < Cb).

(* node laws of the two-stage circuit (assumed) *)
Definition solves (u v1 v2 : R -> R) : Prop := forall t,
  derivable_pt_lim v1 t ((u t - v1 t) / (Ra * Ca) - (v1 t - v2 t) / (Rb * Ca)) /\
  derivable_pt_lim v2 t ((v1 t - v2 t) / (Rb * Cb)).

Definition T_e := Ra * (Ca + Cb) + Rb * Cb.
Definition en (x y : R) := Ca * (x * x) + Cb * (y * y).
Definition dis (x y : R) := x * x / Ra + (x - y) * (x - y) / Rb.

Lemma T_pos : 0 < T_e.
Proof. unfold T_e. apply Rplus_lt_0_compat; apply Rmult_lt_0_compat; lra. Qed.
Lemma en_nonneg : forall x y, 0 <= en x y.
Proof.
  intros x y. unfold en.
  apply Rplus_le_le_0_compat; apply Rmult_le_pos; try lra; apply sq0.
Qed.
Lemma en_le_dis : forall x y, en x y <= T_e * dis x y.
Proof.
  intros x y.
  assert (E : T_e * dis x y - en x y =
    Cb * ((Rb * x - Ra * (y - x)) * (Rb * x - Ra * (y - x))) / (Ra * Rb)
    + Ra * Ca * ((y - x) * (y - x)) / Rb).
  { unfold T_e, dis, en. field; nz. }
  assert (A : 0 <= Cb * ((Rb * x - Ra * (y - x)) * (Rb * x - Ra * (y - x))) / (Ra * Rb)).
  { unfold Rdiv. apply Rmult_le_pos.
    - apply Rmult_le_pos; [lra | apply sq0].
    - left. apply Rinv_0_lt_compat. apply Rmult_lt_0_compat; lra. }
  assert (B : 0 <= Ra * Ca * ((y - x) * (y - x)) / Rb).
  { unfold Rdiv. apply Rmult_le_pos.
    - apply Rmult_le_pos; [apply Rmult_le_pos; lra | apply sq0].
    - left. apply Rinv_0_lt_compat. lra. }
  lra.
Qed.

(* decay of the zero-input circuit *)
Lemma F_deriv : forall w1 w2 k, solves (fun _ => 0) w1 w2 -> forall s,
  derivable_pt_lim (fun s => en (w1 s) (w2 s) * exp (k * s)) s
    ((k * en (w1 s) (w2 s) - 2 * dis (w1 s) (w2 s)) * exp (k * s)).
Proof.
  intros w1 w2 k H s. destruct (H s) as [A B].
  set (e1 := (0 - w1 s) / (Ra * Ca) - (w1 s - w2 s) / (Rb * Ca)).
  set (e2 := (w1 s - w2 s) / (Rb * Cb)).
  assert (A' : derivable_pt_lim w1 s e1) by exact A.
  assert (B' : derivable_pt_lim w2 s e2) by exact B.
  apply d_eq with
    ((Ca * (e1 * w1 s + w1 s * e1) + Cb * (e2 * w2 s + w2 s * e2)) * exp (k * s)
     + en (w1 s) (w2 s) * (exp (k * s) * k)).
  - apply (d_mult (fun s => en (w1 s) (w2 s)) (fun s => exp (k * s))).
    + unfold en.
      apply (d_plus (fun s => Ca * (w1 s * w1 s)) (fun s => Cb * (w2 s * w2 s))).
      * apply (d_scal Ca (fun s => w1 s * w1 s)). apply (d_mult w1 w1); exact A'.
      * apply (d_scal Cb (fun s => w2 s * w2 s)). apply (d_mult w2 w2); exact B'.
    + apply d_exp.
  - unfold e1, e2, en, dis. field; nz.
Qed.

Lemma decay : forall w1 w2, solves (fun _ => 0) w1 w2 -> forall t, 0 <= t ->
  en (w1 t) (w2 t) <= en (w1 0) (w2 0) * exp (- (2 / T_e) * t).
Proof.
  intros w1 w2 H t Ht. set (k := 2 / T_e).
  assert (M : en (w1 t) (w2 t) * exp (k * t) <= en (w1 0) (w2 0)).
  { destruct Ht as [Hlt | Heq].
    - destruct (MVT_cor2 (fun s => en (w1 s) (w2 s) * exp (k * s))
        (fun s => (k * en (w1 s) (w2 s) - 2 * dis (w1 s) (w2 s)) * exp (k * s))
        0 t Hlt (fun c _ => F_deriv w1 w2 k H c)) as [c [E _]].
      cbv beta in E. rewrite Rmult_0_r, exp_0, Rmult_1_r in E.
      assert (G : k * en (w1 c) (w2 c) - 2 * dis (w1 c) (w2 c) <= 0).
      { pose proof (en_le_dis (w1 c) (w2 c)) as L. pose proof T_pos as TP.
        apply Rmult_le_reg_l with T_e; [exact TP |].
        replace (T_e * (k * en (w1 c) (w2 c) - 2 * dis (w1 c) (w2 c)))
          with (2 * en (w1 c) (w2 c) - 2 * (T_e * dis (w1 c) (w2 c)))
          by (unfold k; field; nz).
        rewrite Rmult_0_r. lra. }
      assert (N : (k * en (w1 c) (w2 c) - 2 * dis (w1 c) (w2 c)) * exp (k * c)
                  * (t - 0) <= 0).
      { apply np; [apply np; [exact G | left; apply exp_pos] | lra]. }
      lra.
    - rewrite <- Heq. rewrite Rmult_0_r, exp_0, Rmult_1_r. apply Rle_refl. }
  apply Rmult_le_reg_r with (exp (k * t)); [apply exp_pos |].
  rewrite Rmult_assoc, <- exp_plus.
  replace (- k * t + k * t) with 0 by ring.
  rewrite exp_0, Rmult_1_r. exact M.
Qed.

Lemma decay2 : forall w1 w2, solves (fun _ => 0) w1 w2 -> forall t, 0 <= t ->
  Rabs (w2 t) <= sqrt (en (w1 0) (w2 0) / Cb) * exp (- t / T_e).
Proof.
  intros w1 w2 H t Ht. pose proof (decay w1 w2 H t Ht) as D. pose proof T_pos as TP.
  assert (E0 : 0 <= en (w1 0) (w2 0) / Cb).
  { unfold Rdiv. apply Rmult_le_pos; [apply en_nonneg | left; apply Rinv_0_lt_compat; lra]. }
  set (Y := sqrt (en (w1 0) (w2 0) / Cb) * exp (- t / T_e)).
  assert (HY : 0 <= Y).
  { unfold Y. apply Rmult_le_pos; [apply sqrt_pos | left; apply exp_pos]. }
  assert (YY : Y * Y = en (w1 0) (w2 0) / Cb * exp (- (2 / T_e) * t)).
  { pose proof (sqrt_sqrt _ E0) as Hs. unfold Y.
    transitivity ((sqrt (en (w1 0) (w2 0) / Cb) * sqrt (en (w1 0) (w2 0) / Cb))
                  * (exp (- t / T_e) * exp (- t / T_e))).
    - ring.
    - rewrite Hs, <- exp_plus. f_equal. f_equal. field; nz. }
  rewrite <- (Rabs_right Y) by (apply Rle_ge; exact HY).
  apply Rsqr_le_abs_0. unfold Rsqr. rewrite YY.
  apply Rmult_le_reg_l with Cb; [exact HCb |].
  replace (Cb * (en (w1 0) (w2 0) / Cb * exp (- (2 / T_e) * t)))
    with (en (w1 0) (w2 0) * exp (- (2 / T_e) * t)) by (field; nz).
  apply Rle_trans with (en (w1 t) (w2 t)); [| exact D].
  unfold en.
  assert (0 <= Ca * (w1 t * w1 t)) by (apply Rmult_le_pos; [lra | apply sq0]).
  lra.
Qed.

(* superposition *)
Lemma diff_solves : forall u v1 v2 z1 z2, solves u v1 v2 -> solves u z1 z2 ->
  solves (fun _ => 0) (fun t => v1 t - z1 t) (fun t => v2 t - z2 t).
Proof.
  intros u v1 v2 z1 z2 H G t. destruct (H t) as [A B]. destruct (G t) as [A' B'].
  split.
  - eapply d_eq; [apply (d_minus v1 z1); [exact A | exact A'] |].
    cbv beta. field; nz.
  - eapply d_eq; [apply (d_minus v2 z2); [exact B | exact B'] |].
    cbv beta. field; nz.
Qed.
Lemma add_solves : forall u v1 v2 w1 w2, solves u v1 v2 -> solves (fun _ => 0) w1 w2 ->
  solves u (fun t => v1 t + w1 t) (fun t => v2 t + w2 t).
Proof.
  intros u v1 v2 w1 w2 H G t. destruct (H t) as [A B]. destruct (G t) as [A' B'].
  split.
  - eapply d_eq; [apply (d_plus v1 w1); [exact A | exact A'] |].
    cbv beta. field; nz.
  - eapply d_eq; [apply (d_plus v2 w2); [exact B | exact B'] |].
    cbv beta. field; nz.
Qed.

Theorem unique_forward : forall u v1 v2 z1 z2,
  solves u v1 v2 -> solves u z1 z2 -> v1 0 = z1 0 -> v2 0 = z2 0 ->
  forall t, 0 <= t -> v1 t = z1 t /\ v2 t = z2 t.
Proof.
  intros u v1 v2 z1 z2 H G E1 E2 t Ht.
  pose proof (decay _ _ (diff_solves u v1 v2 z1 z2 H G) t Ht) as D. cbv beta in D.
  rewrite E1, E2 in D.
  replace (en (z1 0 - z1 0) (z2 0 - z2 0)) with 0 in D by (unfold en; ring).
  rewrite Rmult_0_l in D. unfold en in D.
  assert (P1 : 0 <= Ca * ((v1 t - z1 t) * (v1 t - z1 t)))
    by (apply Rmult_le_pos; [lra | apply sq0]).
  assert (P2 : 0 <= Cb * ((v2 t - z2 t) * (v2 t - z2 t)))
    by (apply Rmult_le_pos; [lra | apply sq0]).
  assert (Z1 : v1 t - z1 t = 0) by (apply (sq_zero Ca); [exact HCa | lra]).
  assert (Z2 : v2 t - z2 t = 0) by (apply (sq_zero Cb); [exact HCb | lra]).
  split; lra.
Qed.

(* steady wave *)
Definition ka := 1 / (Ra * Ca).
Definition kb := 1 / (Rb * Ca).
Definition kc := 1 / (Rb * Cb).
Lemma ka_pos : 0 < ka.
Proof. unfold ka, Rdiv. rewrite Rmult_1_l. apply Rinv_0_lt_compat. apply Rmult_lt_0_compat; assumption. Qed.
Lemma kb_pos : 0 < kb.
Proof. unfold kb, Rdiv. rewrite Rmult_1_l. apply Rinv_0_lt_compat. apply Rmult_lt_0_compat; assumption. Qed.
Lemma kc_pos : 0 < kc.
Proof. unfold kc, Rdiv. rewrite Rmult_1_l. apply Rinv_0_lt_compat. apply Rmult_lt_0_compat; assumption. Qed.

Definition Dr (om : R) := ka * kc - om * om.
Definition Di (om : R) := (ka + kb + kc) * om.
Lemma den_nz : forall om, Dr om * Dr om + Di om * Di om <> 0.
Proof.
  intro om. pose proof ka_pos as A. pose proof kb_pos as B. pose proof kc_pos as C.
  destruct (Req_dec om 0) as [E | E].
  - assert (P : 0 < Dr om).
    { unfold Dr. rewrite E. rewrite Rmult_0_r, Rminus_0_r. apply Rmult_lt_0_compat; assumption. }
    assert (0 < Dr om * Dr om) by (apply Rmult_lt_0_compat; assumption).
    pose proof (sq0 (Di om)). apply Rgt_not_eq. lra.
  - assert (N : Di om <> 0).
    { unfold Di. apply Rmult_integral_contrapositive_currified; [lra | exact E]. }
    assert (0 < Di om * Di om) by exact (Rsqr_pos_lt (Di om) N).
    pose proof (sq0 (Dr om)). apply Rgt_not_eq. lra.
Qed.

Definition p2 (om P Q : R) :=
  ka * kc * (P * Dr om - Q * Di om) / (Dr om * Dr om + Di om * Di om).
Definition q2 (om P Q : R) :=
  ka * kc * (P * Di om + Q * Dr om) / (Dr om * Dr om + Di om * Di om).
Definition p1 (om P Q : R) := p2 om P Q + q2 om P Q * om / kc.
Definition q1 (om P Q : R) := q2 om P Q - p2 om P Q * om / kc.

Lemma E_re : forall om P Q, Dr om * p2 om P Q + Di om * q2 om P Q = ka * kc * P.
Proof. intros om P Q. exact (proj1 (solve2 (Dr om) (Di om) (ka * kc) P Q (den_nz om))). Qed.
Lemma E_im : forall om P Q, Di om * p2 om P Q - Dr om * q2 om P Q = - (ka * kc * Q).
Proof. intros om P Q. exact (proj2 (solve2 (Dr om) (Di om) (ka * kc) P Q (den_nz om))). Qed.

Lemma K_cos : forall om P Q,
  q1 om P Q * om = ka * (P - p1 om P Q) - kb * (p1 om P Q - p2 om P Q).
Proof.
  intros om P Q. pose proof kc_pos as C.
  assert (Hid : kc * (q1 om P Q * om - (ka * (P - p1 om P Q) - kb * (p1 om P Q - p2 om P Q)))
              = (Dr om * p2 om P Q + Di om * q2 om P Q) - ka * kc * P).
  { unfold p1, q1, Dr, Di. field; nz. }
  rewrite E_re in Hid.
  replace (ka * kc * P - ka * kc * P) with 0 in Hid by ring.
  apply Rmult_integral in Hid. destruct Hid; lra.
Qed.
Lemma K_sin : forall om P Q,
  - p1 om P Q * om = ka * (Q - q1 om P Q) - kb * (q1 om P Q - q2 om P Q).
Proof.
  intros om P Q. pose proof kc_pos as C.
  assert (Hid : kc * (- p1 om P Q * om - (ka * (Q - q1 om P Q) - kb * (q1 om P Q - q2 om P Q)))
              = - ((Di om * p2 om P Q - Dr om * q2 om P Q) + ka * kc * Q)).
  { unfold p1, q1, Dr, Di. field; nz. }
  rewrite E_im in Hid.
  replace (- (- (ka * kc * Q) + ka * kc * Q)) with 0 in Hid by ring.
  apply Rmult_integral in Hid. destruct Hid; lra.
Qed.

Definition uin (om P Q U0 : R) : R -> R :=
  fun t => U0 + P * cos (om * t) + Q * sin (om * t).
Definition vss1 (om P Q U0 : R) : R -> R :=
  fun t => U0 + p1 om P Q * cos (om * t) + q1 om P Q * sin (om * t).
Definition vss2 (om P Q U0 : R) : R -> R :=
  fun t => U0 + p2 om P Q * cos (om * t) + q2 om P Q * sin (om * t).

Lemma steady_solves : forall om P Q U0,
  solves (uin om P Q U0) (vss1 om P Q U0) (vss2 om P Q U0).
Proof.
  intros om P Q U0 t. split.
  - apply d_eq with (q1 om P Q * om * cos (om * t) - p1 om P Q * om * sin (om * t)).
    + exact (d_wave U0 (p1 om P Q) (q1 om P Q) om t).
    + replace ((uin om P Q U0 t - vss1 om P Q U0 t) / (Ra * Ca)
               - (vss1 om P Q U0 t - vss2 om P Q U0 t) / (Rb * Ca))
        with ((ka * (P - p1 om P Q) - kb * (p1 om P Q - p2 om P Q)) * cos (om * t)
              + (ka * (Q - q1 om P Q) - kb * (q1 om P Q - q2 om P Q)) * sin (om * t))
        by (unfold uin, vss1, vss2, ka, kb; field; nz).
      rewrite <- K_cos, <- K_sin. ring.
  - apply d_eq with (q2 om P Q * om * cos (om * t) - p2 om P Q * om * sin (om * t)).
    + exact (d_wave U0 (p2 om P Q) (q2 om P Q) om t).
    + replace ((vss1 om P Q U0 t - vss2 om P Q U0 t) / (Rb * Cb))
        with (kc * (p1 om P Q - p2 om P Q) * cos (om * t)
              + kc * (q1 om P Q - q2 om P Q) * sin (om * t))
        by (unfold vss1, vss2, kc; field; nz).
      pose proof kc_pos as C. unfold p1, q1. field; nz.
Qed.

(* existence for any initial voltages *)
Definition mm := ka + kb + kc.
Definition qq := ka * kc.
Definition dd := sqrt (mm * mm - 4 * qq).
Definition l1 := (- mm + dd) / 2.
Definition l2 := (- mm - dd) / 2.

Lemma disc_pos : 0 < mm * mm - 4 * qq.
Proof.
  pose proof ka_pos as A. pose proof kb_pos as B. pose proof kc_pos as C.
  replace (mm * mm - 4 * qq)
    with ((ka - kc) * (ka - kc) + 2 * (kb * (ka + kc)) + kb * kb)
    by (unfold mm, qq; ring).
  pose proof (sq0 (ka - kc)).
  assert (0 < kb * (ka + kc)) by (apply Rmult_lt_0_compat; lra).
  assert (0 < kb * kb) by (apply Rmult_lt_0_compat; lra).
  lra.
Qed.
Lemma dd_sq : dd * dd = mm * mm - 4 * qq.
Proof. unfold dd. apply sqrt_sqrt. left. apply disc_pos. Qed.
Lemma dd_pos : 0 < dd.
Proof. unfold dd. apply sqrt_lt_R0. apply disc_pos. Qed.
Lemma root1 : l1 * l1 + mm * l1 + qq = 0.
Proof.
  unfold l1. replace ((- mm + dd) / 2 * ((- mm + dd) / 2) + mm * ((- mm + dd) / 2) + qq)
    with ((dd * dd - mm * mm) / 4 + qq) by field.
  rewrite dd_sq. field.
Qed.
Lemma root2 : l2 * l2 + mm * l2 + qq = 0.
Proof.
  unfold l2. replace ((- mm - dd) / 2 * ((- mm - dd) / 2) + mm * ((- mm - dd) / 2) + qq)
    with ((dd * dd - mm * mm) / 4 + qq) by field.
  rewrite dd_sq. field.
Qed.
Lemma mode_id : forall l, l * l + mm * l + qq = 0 ->
  (1 + l / kc) * l = - (ka + kb) * (1 + l / kc) + kb.
Proof.
  intros l H. pose proof kc_pos as C.
  assert (Hid : kc * ((1 + l / kc) * l - (- (ka + kb) * (1 + l / kc) + kb))
              = l * l + mm * l + qq).
  { unfold mm, qq. field; nz. }
  rewrite H in Hid. apply Rmult_integral in Hid. destruct Hid; lra.
Qed.
Lemma rhs1 : forall X Y,
  (0 - X) / (Ra * Ca) - (X - Y) / (Rb * Ca) = - (ka + kb) * X + kb * Y.
Proof. intros X Y. unfold ka, kb. field; nz. Qed.
Lemma rhs2 : forall X, X / (Rb * Cb) = kc * X.
Proof. intro X. unfold kc. field; nz. Qed.

Definition tr1 (al be : R) : R -> R :=
  fun t => al * (1 + l1 / kc) * exp (l1 * t) + be * (1 + l2 / kc) * exp (l2 * t).
Definition tr2 (al be : R) : R -> R :=
  fun t => al * exp (l1 * t) + be * exp (l2 * t).

Lemma tr_solves : forall al be, solves (fun _ => 0) (tr1 al be) (tr2 al be).
Proof.
  intros al be t. split.
  - apply d_eq with (al * (1 + l1 / kc) * (exp (l1 * t) * l1)
                     + be * (1 + l2 / kc) * (exp (l2 * t) * l2)).
    + exact (d_2exp (al * (1 + l1 / kc)) l1 (be * (1 + l2 / kc)) l2 t).
    + cbv beta. rewrite rhs1. unfold tr1, tr2.
      transitivity (al * exp (l1 * t) * ((1 + l1 / kc) * l1)
                    + be * exp (l2 * t) * ((1 + l2 / kc) * l2)).
      * ring.
      * rewrite (mode_id l1 root1), (mode_id l2 root2). ring.
  - apply d_eq with (al * (exp (l1 * t) * l1) + be * (exp (l2 * t) * l2)).
    + exact (d_2exp al l1 be l2 t).
    + rewrite rhs2. unfold tr1, tr2. pose proof kc_pos as C. field; nz.
Qed.

Theorem exists_solution : forall om P Q U0 x0 y0, exists v1 v2,
  solves (uin om P Q U0) v1 v2 /\ v1 0 = x0 /\ v2 0 = y0.
Proof.
  intros om P Q U0 x0 y0.
  set (X := x0 - vss1 om P Q U0 0). set (Y := y0 - vss2 om P Q U0 0).
  set (al := (kc * (X - Y) - l2 * Y) / (l1 - l2)).
  exists (fun t => vss1 om P Q U0 t + tr1 al (Y - al) t).
  exists (fun t => vss2 om P Q U0 t + tr2 al (Y - al) t).
  assert (N : l1 - l2 <> 0).
  { pose proof dd_pos. unfold l1, l2. lra. }
  assert (Z1 : exp (l1 * 0) = 1) by (rewrite Rmult_0_r; apply exp_0).
  assert (Z2 : exp (l2 * 0) = 1) by (rewrite Rmult_0_r; apply exp_0).
  pose proof kc_pos as C.
  split.
  { exact (add_solves _ _ _ _ _ (steady_solves om P Q U0) (tr_solves al (Y - al))). }
  split; cbv beta.
  - unfold tr1. rewrite Z1, Z2. unfold al, Y, X. field; nz.
  - unfold tr2. rewrite Z1, Z2. unfold Y. ring.
Qed.

(* bound, waiting time, and the ladder asset *)
Definition Kc (om P Q U0 x0 y0 : R) :=
  sqrt (en (x0 - vss1 om P Q U0 0) (y0 - vss2 om P Q U0 0) / Cb).

Theorem transient_bound : forall om P Q U0 v1 v2,
  solves (uin om P Q U0) v1 v2 -> forall t, 0 <= t ->
  Rabs (v2 t - vss2 om P Q U0 t) <= Kc om P Q U0 (v1 0) (v2 0) * exp (- t / T_e).
Proof.
  intros om P Q U0 v1 v2 H t Ht.
  exact (decay2 _ _ (diff_solves _ _ _ _ _ H (steady_solves om P Q U0)) t Ht).
Qed.

Lemma wait_time : forall K e t, 0 < e -> T_e * ln (K / e) <= t ->
  K * exp (- t / T_e) <= e.
Proof.
  intros K e t He Ht. pose proof T_pos as TP.
  destruct (Rle_dec K 0) as [HK | HK].
  - apply Rle_trans with 0; [apply np; [exact HK | left; apply exp_pos] | lra].
  - assert (K0 : 0 < K) by lra.
    assert (Ke : 0 < K / e).
    { unfold Rdiv. apply Rmult_lt_0_compat; [exact K0 | apply Rinv_0_lt_compat; exact He]. }
    assert (L : ln (K / e) <= t / T_e).
    { apply Rmult_le_reg_l with T_e; [exact TP |].
      replace (T_e * (t / T_e)) with t by (field; nz). exact Ht. }
    assert (M : K / e <= exp (t / T_e)).
    { rewrite <- (exp_ln (K / e)) by exact Ke.
      destruct L as [L | L]; [left; apply exp_increasing; exact L | rewrite L; apply Rle_refl]. }
    assert (M2 : e * (K / e) <= e * exp (t / T_e)).
    { apply Rmult_le_compat_l; [lra | exact M]. }
    replace (e * (K / e)) with K in M2 by (field; nz).
    replace (- t / T_e) with (- (t / T_e)) by (field; nz).
    rewrite exp_Ropp.
    apply Rmult_le_reg_r with (exp (t / T_e)); [apply exp_pos |].
    rewrite Rmult_assoc, Rinv_l, Rmult_1_r by (apply Rgt_not_eq, exp_pos).
    exact M2.
Qed.

Definition rc2 (om : R) : list asset_v1.stg :=
  [asset_v1.Stg Ra 0 0 (om * Ca); asset_v1.Stg Rb 0 0 (om * Cb)].

(* the steady wave is what the ladder asset says (phasor p2 - i q2) *)
Theorem steady_is_ladder : forall om P Q,
  asset_v1.vr (asset_v1.run (rc2 om) (asset_v1.S4 (p2 om P Q) (- q2 om P Q) 0 0)) = P /\
  asset_v1.vi (asset_v1.run (rc2 om) (asset_v1.S4 (p2 om P Q) (- q2 om P Q) 0 0)) = - Q.
Proof.
  intros om P Q. pose proof ka_pos as A. pose proof kc_pos as C.
  cbv beta iota zeta delta [rc2 asset_v1.run asset_v1.step asset_v1.series
                            asset_v1.shunt asset_v1.vr asset_v1.vi].
  split.
  - transitivity ((Dr om * p2 om P Q + Di om * q2 om P Q) / (ka * kc)).
    + unfold Dr, Di, ka, kb, kc. field; nz.
    + rewrite E_re. field; nz.
  - transitivity ((Di om * p2 om P Q - Dr om * q2 om P Q) / (ka * kc)).
    + unfold Dr, Di, ka, kb, kc. field; nz.
    + rewrite E_im. field; nz.
Qed.

(* the decay time T_e is the first-order coefficient of the same ladder *)
Theorem T_from_ladder : forall om,
  asset_v1.vi (asset_v1.run (rc2 om) asset_v1.open_end) = om * T_e.
Proof.
  intro om.
  cbv beta iota zeta delta [rc2 asset_v1.run asset_v1.step asset_v1.series
                            asset_v1.shunt asset_v1.vi asset_v1.open_end].
  unfold T_e. ring.
Qed.

(* the closed circuit: input to output *)
Theorem two_stage_closed : forall om P Q U0 x0 y0,
  (exists v1 v2, solves (uin om P Q U0) v1 v2 /\ v1 0 = x0 /\ v2 0 = y0) /\
  (forall v1 v2, solves (uin om P Q U0) v1 v2 -> v1 0 = x0 -> v2 0 = y0 ->
     forall t, 0 <= t ->
       Rabs (v2 t - vss2 om P Q U0 t) <= Kc om P Q U0 x0 y0 * exp (- t / T_e) /\
       (forall e, 0 < e -> T_e * ln (Kc om P Q U0 x0 y0 / e) <= t ->
          Rabs (v2 t - vss2 om P Q U0 t) <= e)) /\
  (asset_v1.vr (asset_v1.run (rc2 om) (asset_v1.S4 (p2 om P Q) (- q2 om P Q) 0 0)) = P /\
   asset_v1.vi (asset_v1.run (rc2 om) (asset_v1.S4 (p2 om P Q) (- q2 om P Q) 0 0)) = - Q).
Proof.
  intros om P Q U0 x0 y0. split; [apply exists_solution |].
  split; [| apply steady_is_ladder].
  intros v1 v2 H E1 E2 t Ht.
  assert (B : Rabs (v2 t - vss2 om P Q U0 t) <= Kc om P Q U0 x0 y0 * exp (- t / T_e)).
  { rewrite <- E1, <- E2. apply transient_bound; assumption. }
  split; [exact B |].
  intros e He Hw. apply Rle_trans with (1 := B). apply wait_time; assumption.
Qed.

End Circuit.

Print Assumptions two_stage_closed.
Print Assumptions unique_forward.
