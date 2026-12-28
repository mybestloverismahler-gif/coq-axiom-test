(* r070_orthogonality_v1.v (2026-12-28)  実行前
   R070: 両端固定モードの直交性。下位: b_eigenvalue_v1 の微分補題 *)
Require Import Reals ZArith Lra Lia.
Require Import b_eigenvalue_v1.
Open Scope R_scope.

Definition smode (L : R) (n : nat) (x : R) : R := sin (INR n * PI / L * x).

Lemma ftc : forall (F f : R -> R) (a b : R) (pr : Riemann_integrable f a b),
  a <= b -> (forall x, derivable_pt_lim F x (f x)) -> continuity f ->
  RiemannInt pr = F b - F a.
Proof.
  intros F f a b pr Hab HF Hc.
  pose (D := (fun x => exist (fun l => derivable_pt_abs F x l) (f x) (HF x))
             : derivable F).
  assert (Hc' : continuity (derive F D)) by exact Hc.
  pose (G := @mkC1 F D Hc').
  assert (pr2 : Riemann_integrable (derive G (diff0 G)) a b).
  { apply continuity_implies_RiemannInt; [exact Hab | ].
    intros x _. apply (cont1 G). }
  transitivity (RiemannInt pr2).
  - apply RiemannInt_P18; [exact Hab | intros x _; reflexivity].
  - exact (@FTC_Riemann G a b pr2).
Qed.

Lemma smode_product_continuity : forall L m n,
  continuity (fun x => smode L m x * smode L n x).
Proof.
  intros L m n x. apply derivable_continuous_pt. unfold smode.
  set (a := INR m * PI / L). set (b := INR n * PI / L).
  exists (cos (a * x) * a * sin (b * x) + sin (a * x) * (cos (b * x) * b)).
  exact (derivable_pt_lim_mult _ _ _ _ _ (d_sin a x) (d_sin b x)).
Qed.

Lemma smode_product_integrable : forall L m n, 0 < L ->
  Riemann_integrable (fun x => smode L m x * smode L n x) 0 L.
Proof.
  intros L m n HL. apply continuity_implies_RiemannInt; [lra | ].
  intros x _. apply smode_product_continuity.
Qed.

(* 経路1: 積和公式と微積分学の基本定理 *)
Theorem r070_orthogonal :
  forall (L : R) (m n : nat)
    (pr : Riemann_integrable (fun x => smode L m x * smode L n x) 0 L),
    0 < L -> (1 <= m)%nat -> (1 <= n)%nat -> m <> n ->
    RiemannInt pr = 0.
Proof.
  intros L m n pr HL Hm Hn Hmn.
  pose (a := INR m * PI / L). pose (b := INR n * PI / L).
  assert (Ha : 0 < a).
  { apply Rdiv_lt_0_compat; [ | exact HL].
    apply Rmult_lt_0_compat; [apply lt_0_INR; lia | apply PI_RGT_0]. }
  assert (Hb : 0 < b).
  { apply Rdiv_lt_0_compat; [ | exact HL].
    apply Rmult_lt_0_compat; [apply lt_0_INR; lia | apply PI_RGT_0]. }
  assert (Hab : a - b <> 0).
  { intro E. apply Hmn. apply INR_eq. apply Rmult_eq_reg_r with (PI / L).
    - unfold a, b, Rdiv in *. lra.
    - apply Rgt_not_eq. apply Rdiv_lt_0_compat; [apply PI_RGT_0 | exact HL]. }
  assert (Hs : a + b <> 0) by lra.
  assert (DF : forall x, derivable_pt_lim
      (fun t => / (2 * (a - b)) * sin ((a - b) * t)
                - / (2 * (a + b)) * sin ((a + b) * t))
      x (sin (a * x) * sin (b * x))).
  { intro x.
    refine (deq _ _ _ _ (derivable_pt_lim_minus _ _ _ _ _
              (derivable_pt_lim_scal _ (/ (2 * (a - b))) _ _ (d_sin (a - b) x))
              (derivable_pt_lim_scal _ (/ (2 * (a + b))) _ _ (d_sin (a + b) x))) _).
    replace ((a - b) * x) with (a * x - b * x) by ring.
    replace ((a + b) * x) with (a * x + b * x) by ring.
    rewrite cos_minus, cos_plus. field; repeat split; assumption. }
  assert (S1 : sin ((a - b) * L) = 0).
  { apply sin_eq_0_1. exists (Z.of_nat m - Z.of_nat n)%Z.
    rewrite minus_IZR, <- !INR_IZR_INZ. unfold a, b. field; lra. }
  assert (S2 : sin ((a + b) * L) = 0).
  { apply sin_eq_0_1. exists (Z.of_nat m + Z.of_nat n)%Z.
    rewrite plus_IZR, <- !INR_IZR_INZ. unfold a, b. field; lra. }
  rewrite (ftc _ _ 0 L pr (Rlt_le _ _ HL) DF (smode_product_continuity L m n)).
  cbv beta. rewrite S1, S2, !Rmult_0_r, sin_0. ring.
Qed.

Theorem r070_norm :
  forall (L : R) (n : nat)
    (pr : Riemann_integrable (fun x => smode L n x * smode L n x) 0 L),
    0 < L -> (1 <= n)%nat -> RiemannInt pr = L / 2.
Proof.
  intros L n pr HL Hn.
  pose (a := INR n * PI / L).
  assert (Ha : 0 < a).
  { apply Rdiv_lt_0_compat; [ | exact HL].
    apply Rmult_lt_0_compat; [apply lt_0_INR; lia | apply PI_RGT_0]. }
  assert (DF : forall x, derivable_pt_lim
      (fun t => / 2 * t - / (4 * a) * sin ((2 * a) * t))
      x (sin (a * x) * sin (a * x))).
  { intro x.
    refine (deq _ _ _ _ (derivable_pt_lim_minus _ _ _ _ _
              (d_lin (/ 2) x)
              (derivable_pt_lim_scal _ (/ (4 * a)) _ _ (d_sin (2 * a) x))) _).
    replace (2 * a * x) with (2 * (a * x)) by ring.
    rewrite cos_2a_sin. field; lra. }
  assert (S0 : sin ((2 * a) * L) = 0).
  { apply sin_eq_0_1. exists (2 * Z.of_nat n)%Z.
    rewrite mult_IZR, <- INR_IZR_INZ. unfold a. field; lra. }
  rewrite (ftc _ _ 0 L pr (Rlt_le _ _ HL) DF (smode_product_continuity L n n)).
  cbv beta. rewrite S0, !Rmult_0_r, sin_0. unfold Rdiv. ring.
Qed.

(* 経路2: 微分方程式と両端条件だけを使う (正弦の式を使わない) *)
Theorem r070_orthogonal_ode :
  forall (L lam mu : R) (y1 d1 y2 d2 : R -> R)
    (pr : Riemann_integrable (fun x => y1 x * y2 x) 0 L),
    0 < L -> lam <> mu ->
    (forall x, derivable_pt_lim y1 x (d1 x)) ->
    (forall x, derivable_pt_lim d1 x (- lam * y1 x)) ->
    (forall x, derivable_pt_lim y2 x (d2 x)) ->
    (forall x, derivable_pt_lim d2 x (- mu * y2 x)) ->
    y1 0 = 0 -> y1 L = 0 -> y2 0 = 0 -> y2 L = 0 ->
    RiemannInt pr = 0.
Proof.
  intros L lam mu y1 d1 y2 d2 pr HL Hne H1 H1' H2 H2' A0 AL B0 BL.
  assert (Hd : mu - lam <> 0) by (apply Rminus_eq_contra, not_eq_sym, Hne).
  assert (Hc : continuity (fun x => y1 x * y2 x)).
  { intro x. apply derivable_continuous_pt.
    exists (d1 x * y2 x + y1 x * d2 x).
    exact (derivable_pt_lim_mult _ _ _ _ _ (H1 x) (H2 x)). }
  assert (DF : forall x, derivable_pt_lim
      (fun t => / (mu - lam) * (d1 t * y2 t - y1 t * d2 t)) x (y1 x * y2 x)).
  { intro x.
    refine (deq _ _ _ _ (derivable_pt_lim_scal _ (/ (mu - lam)) _ _
      (derivable_pt_lim_minus _ _ _ _ _
         (derivable_pt_lim_mult _ _ _ _ _ (H1' x) (H2 x))
         (derivable_pt_lim_mult _ _ _ _ _ (H1 x) (H2' x)))) _).
    field; assumption. }
  rewrite (ftc _ _ 0 L pr (Rlt_le _ _ HL) DF Hc).
  cbv beta. rewrite A0, AL, B0, BL. ring.
Qed.

Print Assumptions r070_orthogonal.
Print Assumptions r070_norm.
Print Assumptions r070_orthogonal_ode.
