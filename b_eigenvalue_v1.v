(* b_eigenvalue_v1.v (2026-12-28)  未コンパイル
   B: 両端固定の固有値。下位: h009_affine_supplement_v2
   限定: y'' = -lam*y が実数全体で成り立つと仮定 (閉区間版より強い) *)
Require Import Reals ZArith Lra Lia.
Require Import h009_affine_supplement_v2.
Open Scope R_scope.

Ltac clean := unfold plus_fct, minus_fct, mult_fct, mult_real_fct, id; cbv beta.

Lemma deq : forall f x a b,
  derivable_pt_lim f x a -> a = b -> derivable_pt_lim f x b.
Proof. intros f x a b H E. subst b. exact H. Qed.

Lemma d_lin : forall k x, derivable_pt_lim (fun t => k * t) x k.
Proof.
  intros k x.
  refine (deq _ _ _ _ (derivable_pt_lim_scal id k x 1 (derivable_pt_lim_id x)) _).
  ring.
Qed.

Lemma d_exp : forall k x,
  derivable_pt_lim (fun t => exp (k * t)) x (exp (k * x) * k).
Proof.
  intros k x.
  exact (derivable_pt_lim_comp (fun t => k * t) exp x k (exp (k * x))
           (d_lin k x) (derivable_pt_lim_exp (k * x))).
Qed.

Lemma d_sin : forall k x,
  derivable_pt_lim (fun t => sin (k * t)) x (cos (k * x) * k).
Proof.
  intros k x.
  exact (derivable_pt_lim_comp (fun t => k * t) sin x k (cos (k * x))
           (d_lin k x) (derivable_pt_lim_sin (k * x))).
Qed.

Lemma d_cos : forall k x,
  derivable_pt_lim (fun t => cos (k * t)) x (- sin (k * x) * k).
Proof.
  intros k x.
  exact (derivable_pt_lim_comp (fun t => k * t) cos x k (- sin (k * x))
           (d_lin k x) (derivable_pt_lim_cos (k * x))).
Qed.

Theorem b_fixed_fixed_necessity :
  forall (L lam : R) (y y' : R -> R),
    0 < L ->
    (forall x, derivable_pt_lim y x (y' x)) ->
    (forall x, derivable_pt_lim y' x (- lam * y x)) ->
    y 0 = 0 -> y L = 0 ->
    (exists x, y x <> 0) ->
    exists n : nat, (1 <= n)%nat /\ lam = (INR n * PI / L) ^ 2.
Proof.
  intros L lam y y' HL Hy Hy' Hy0 HyL [x0 Hx0].
  destruct (Rtotal_order lam 0) as [Hneg | [Hzero | Hpos]].
  - (* lam < 0 *)
    exfalso. apply Hx0.
    assert (Hk : exists k, 0 < k /\ lam = - (k * k)).
    { exists (sqrt (- lam)). split.
      - apply sqrt_lt_R0. lra.
      - rewrite sqrt_sqrt; lra. }
    destruct Hk as [k [Hk0 Hk]].
    assert (HU : forall t, derivable_pt_lim
              (fun s => (y' s - k * y s) * exp (k * s)) t 0).
    { intro t.
      assert (D1 := derivable_pt_lim_minus _ _ _ _ _ (Hy' t)
                      (derivable_pt_lim_scal _ k _ _ (Hy t))).
      refine (deq _ _ _ _ (derivable_pt_lim_mult _ _ _ _ _ D1 (d_exp k t)) _).
      clean. rewrite Hk. ring. }
    assert (HV : forall t, derivable_pt_lim
              (fun s => (y' s + k * y s) * exp (- k * s)) t 0).
    { intro t.
      assert (D1 := derivable_pt_lim_plus _ _ _ _ _ (Hy' t)
                      (derivable_pt_lim_scal _ k _ _ (Hy t))).
      refine (deq _ _ _ _ (derivable_pt_lim_mult _ _ _ _ _ D1 (d_exp (- k) t)) _).
      clean. rewrite Hk. ring. }
    assert (EU : forall x, (y' x - k * y x) * exp (k * x) = y' 0).
    { intro x. pose proof (zero_derivative_constant _ HU x 0) as E.
      cbv beta in E. rewrite E, Hy0, !Rmult_0_r, exp_0. ring. }
    assert (EV : forall x, (y' x + k * y x) * exp (- k * x) = y' 0).
    { intro x. pose proof (zero_derivative_constant _ HV x 0) as E.
      cbv beta in E. rewrite E, Hy0, !Rmult_0_r, exp_0. ring. }
    assert (HyL' : y' L = 0).
    { pose proof (EU L) as E1. pose proof (EV L) as E2.
      rewrite HyL, Rmult_0_r in E1, E2.
      rewrite Rminus_0_r in E1. rewrite Rplus_0_r in E2.
      assert (Hlt : exp (- k * L) < exp (k * L)).
      { apply exp_increasing.
        assert (0 < k * L) by (apply Rmult_lt_0_compat; lra). lra. }
      assert (Hz : y' L * (exp (k * L) - exp (- k * L)) = 0)
        by (rewrite Rmult_minus_distr_l; lra).
      destruct (Rmult_integral _ _ Hz); lra. }
    assert (Hd0 : y' 0 = 0).
    { rewrite <- (EU L), HyL, HyL'. ring. }
    pose proof (EU x0) as E1. pose proof (EV x0) as E2.
    rewrite Hd0 in E1, E2.
    assert (P1 := exp_pos (k * x0)). assert (P2 := exp_pos (- k * x0)).
    destruct (Rmult_integral _ _ E1) as [A1 | A1]; [ | lra].
    destruct (Rmult_integral _ _ E2) as [A2 | A2]; [ | lra].
    assert (Hz : k * y x0 = 0) by lra.
    destruct (Rmult_integral _ _ Hz); lra.
  - (* lam = 0 : H009 affine を使う *)
    exfalso. apply Hx0.
    assert (Hz : forall t, derivable_pt_lim y' t 0).
    { intro t. refine (deq _ _ _ _ (Hy' t) _). rewrite Hzero. ring. }
    rewrite (h009_affine_whole_line L 0 0 y y' HL Hy Hz Hy0 HyL x0).
    field; lra.
  - (* lam > 0 *)
    assert (Hk : exists k, 0 < k /\ lam = k * k).
    { exists (sqrt lam). split.
      - apply sqrt_lt_R0. lra.
      - rewrite sqrt_sqrt; lra. }
    destruct Hk as [k [Hk0 Hk]].
    set (A := y' 0 / k).
    assert (HAk : A * k = y' 0) by (unfold A; field; lra).
    pose (w := fun t => y t - A * sin (k * t)).
    pose (w1 := fun t => y' t - (A * k) * cos (k * t)).
    assert (Dw : forall t, derivable_pt_lim w t (w1 t)).
    { intro t.
      refine (deq _ _ _ _ (derivable_pt_lim_minus _ _ _ _ _ (Hy t)
                (derivable_pt_lim_scal _ A _ _ (d_sin k t))) _).
      unfold w1. ring. }
    assert (Dw1 : forall t, derivable_pt_lim w1 t (- lam * w t)).
    { intro t.
      refine (deq _ _ _ _ (derivable_pt_lim_minus _ _ _ _ _ (Hy' t)
                (derivable_pt_lim_scal _ (A * k) _ _ (d_cos k t))) _).
      unfold w. rewrite Hk. ring. }
    assert (HE : forall t, derivable_pt_lim
              (fun s => w1 s * w1 s + lam * (w s * w s)) t 0).
    { intro t.
      refine (deq _ _ _ _ (derivable_pt_lim_plus _ _ _ _ _
                (derivable_pt_lim_mult _ _ _ _ _ (Dw1 t) (Dw1 t))
                (derivable_pt_lim_scal _ lam _ _
                   (derivable_pt_lim_mult _ _ _ _ _ (Dw t) (Dw t)))) _).
      ring. }
    assert (Hw0 : w 0 = 0).
    { unfold w. rewrite Hy0, Rmult_0_r, sin_0. ring. }
    assert (Hw10 : w1 0 = 0).
    { unfold w1. rewrite Rmult_0_r, cos_0, HAk. ring. }
    assert (Hsol : forall x, y x = A * sin (k * x)).
    { intro x. pose proof (zero_derivative_constant _ HE x 0) as E.
      cbv beta in E. rewrite Hw0, Hw10 in E.
      assert (S1 : 0 <= w1 x * w1 x) by exact (Rle_0_sqr (w1 x)).
      destruct (Req_dec (w x) 0) as [W | W].
      - unfold w in W. lra.
      - assert (S2 : 0 < w x * w x) by exact (Rsqr_pos_lt (w x) W).
        assert (S3 : 0 < lam * (w x * w x))
          by (apply Rmult_lt_0_compat; lra).
        lra. }
    assert (HsinL : sin (k * L) = 0).
    { pose proof (Hsol L) as E. rewrite HyL in E. symmetry in E.
      destruct (Rmult_integral _ _ E) as [HA | HS]; [ | exact HS].
      exfalso. apply Hx0. rewrite Hsol, HA. ring. }
    destruct (sin_eq_0_0 _ HsinL) as [m Hm].
    assert (HkL : 0 < k * L) by (apply Rmult_lt_0_compat; lra).
    assert (Hm0 : (0 < m)%Z).
    { apply lt_IZR. apply Rmult_lt_reg_r with PI.
      - apply PI_RGT_0.
      - rewrite Rmult_0_l, <- Hm. exact HkL. }
    exists (Z.to_nat m). split.
    + lia.
    + rewrite INR_IZR_INZ, Z2Nat.id by lia.
      rewrite <- Hm, Hk. field; lra.
Qed.

Theorem b_fixed_fixed_existence :
  forall (L : R) (n : nat), 0 < L -> (1 <= n)%nat ->
    exists y y' : R -> R,
      (forall x, derivable_pt_lim y x (y' x)) /\
      (forall x, derivable_pt_lim y' x (- (INR n * PI / L) ^ 2 * y x)) /\
      y 0 = 0 /\ y L = 0 /\ (exists x, y x <> 0).
Proof.
  intros L n HL Hn.
  set (k := INR n * PI / L).
  assert (Hk0 : 0 < k).
  { unfold k. apply Rdiv_lt_0_compat; [ | exact HL].
    apply Rmult_lt_0_compat; [apply lt_0_INR; lia | apply PI_RGT_0]. }
  exists (fun t => sin (k * t)), (fun t => k * cos (k * t)).
  split; [ | split; [ | split; [ | split ] ] ].
  - intro x. refine (deq _ _ _ _ (d_sin k x) _). clean. ring.
  - intro x.
    refine (deq _ _ _ _ (derivable_pt_lim_scal _ k _ _ (d_cos k x)) _).
    clean. ring.
  - cbv beta. rewrite Rmult_0_r. apply sin_0.
  - cbv beta. replace (k * L) with (INR n * PI) by (unfold k; field; lra).
    apply sin_eq_0_1. exists (Z.of_nat n). rewrite <- INR_IZR_INZ. reflexivity.
  - exists (PI / (2 * k)). cbv beta.
    replace (k * (PI / (2 * k))) with (PI / 2) by (field; lra).
    rewrite sin_PI2. lra.
Qed.

Print Assumptions b_fixed_fixed_necessity.
Print Assumptions b_fixed_fixed_existence.
