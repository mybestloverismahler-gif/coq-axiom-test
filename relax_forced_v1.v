(* relax_forced_v1.v (2026-12-28)  未コンパイル
   入力が時間変化する一次系: y' = k (u - y)
   下位: h009_affine_supplement_v2 の zero_derivative_constant
   限定: 式は実数全体で成り立つと仮定。F' = exp(k t) k u(t) となる F は
         仮定として受け取る (積分の存在は証明しない)。新しい公理なし。 *)
Require Import Reals Lra.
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

Lemma exp_cancel : forall k t, exp (- k * t) * exp (k * t) = 1.
Proof.
  intros k t. rewrite <- exp_plus.
  replace (- k * t + k * t) with 0 by ring. apply exp_0.
Qed.

(* 1. 一意性: 解はこの形しかない *)
Theorem forced_relax_unique :
  forall (k : R) (y u F : R -> R),
    (forall t, derivable_pt_lim y t (k * (u t - y t))) ->
    (forall t, derivable_pt_lim F t (exp (k * t) * (k * u t))) ->
    forall t, y t = exp (- k * t) * (y 0 + F t - F 0).
Proof.
  intros k y u F Hy HF t.
  assert (G : forall s, derivable_pt_lim (fun r => y r * exp (k * r) - F r) s 0).
  { intro s.
    refine (deq _ _ _ _ (derivable_pt_lim_minus _ _ _ _ _
              (derivable_pt_lim_mult _ _ _ _ _ (Hy s) (d_exp k s)) (HF s)) _).
    clean. ring. }
  pose proof (zero_derivative_constant _ G t 0) as E. cbv beta in E.
  rewrite Rmult_0_r, exp_0, Rmult_1_r in E.
  replace (y 0 + F t - F 0) with (y t * exp (k * t)) by lra.
  replace (exp (- k * t) * (y t * exp (k * t)))
    with (y t * (exp (- k * t) * exp (k * t))) by ring.
  rewrite exp_cancel. ring.
Qed.

(* 2. 存在: この形は初期値と式を満たす *)
Theorem forced_relax_exists :
  forall (k y0 : R) (u F : R -> R),
    (forall t, derivable_pt_lim F t (exp (k * t) * (k * u t))) ->
    let Y := fun t => exp (- k * t) * (y0 + F t - F 0) in
    Y 0 = y0 /\ (forall t, derivable_pt_lim Y t (k * (u t - Y t))).
Proof.
  intros k y0 u F HF Y. split.
  - unfold Y. rewrite Rmult_0_r, exp_0. ring.
  - intro t. unfold Y.
    assert (D : derivable_pt_lim (fun r => y0 + F r - F 0) t
                  (exp (k * t) * (k * u t))).
    { refine (deq _ _ _ _ (derivable_pt_lim_minus _ _ _ _ _
                (derivable_pt_lim_plus _ _ _ _ _
                   (derivable_pt_lim_const y0 t) (HF t))
                (derivable_pt_lim_const (F 0) t)) _).
      ring. }
    refine (deq _ _ _ _ (derivable_pt_lim_mult _ _ _ _ _ (d_exp (- k) t) D) _).
    clean.
    replace (exp (- k * t) * (exp (k * t) * (k * u t)))
      with ((exp (- k * t) * exp (k * t)) * (k * u t)) by ring.
    rewrite exp_cancel. ring.
Qed.

(* 3. 入力が一定の場合 (R694 と同じ形を導く) *)
Theorem relax_constant_input :
  forall (k ueq : R) (y : R -> R),
    (forall t, derivable_pt_lim y t (k * (ueq - y t))) ->
    forall t, y t = ueq + (y 0 - ueq) * exp (- k * t).
Proof.
  intros k ueq y Hy t.
  assert (HF : forall s, derivable_pt_lim (fun r => ueq * exp (k * r)) s
                 (exp (k * s) * (k * ueq))).
  { intro s.
    refine (deq _ _ _ _
              (derivable_pt_lim_scal _ ueq _ _ (d_exp k s)) _).
    ring. }
  rewrite (forced_relax_unique k y (fun _ => ueq) _ Hy HF t).
  rewrite Rmult_0_r, exp_0.
  replace (exp (- k * t) * (y 0 + ueq * exp (k * t) - ueq * 1))
    with ((y 0 - ueq) * exp (- k * t) + ueq * (exp (- k * t) * exp (k * t)))
    by ring.
  rewrite exp_cancel. ring.
Qed.

(* 4. 入力が指数型で変化する場合 (k1 <> k2) *)
Theorem relax_exp_input :
  forall (k1 k2 a b : R) (y : R -> R),
    k1 <> k2 ->
    (forall t, derivable_pt_lim y t (k2 * ((a + b * exp (- k1 * t)) - y t))) ->
    forall t, y t = a + b * k2 / (k2 - k1) * exp (- k1 * t)
                    + (y 0 - a - b * k2 / (k2 - k1)) * exp (- k2 * t).
Proof.
  intros k1 k2 a b y Hne Hy t.
  assert (Hd : k2 - k1 <> 0) by (intro Z; apply Hne; lra).
  assert (HF : forall s, derivable_pt_lim
            (fun r => a * exp (k2 * r) + b * k2 / (k2 - k1) * exp ((k2 - k1) * r))
            s (exp (k2 * s) * (k2 * (a + b * exp (- k1 * s))))).
  { intro s.
    refine (deq _ _ _ _ (derivable_pt_lim_plus _ _ _ _ _
              (derivable_pt_lim_scal _ a _ _ (d_exp k2 s))
              (derivable_pt_lim_scal _ (b * k2 / (k2 - k1)) _ _
                 (d_exp (k2 - k1) s))) _).
    replace (exp ((k2 - k1) * s)) with (exp (k2 * s) * exp (- k1 * s))
      by (rewrite <- exp_plus; f_equal; ring).
    field. exact Hd. }
  rewrite (forced_relax_unique k2 y (fun r => a + b * exp (- k1 * r)) _ Hy HF t).
  rewrite !Rmult_0_r, exp_0.
  replace (exp ((k2 - k1) * t)) with (exp (k2 * t) * exp (- k1 * t))
    by (rewrite <- exp_plus; f_equal; ring).
  replace (exp (- k2 * t) *
             (y 0 + (a * exp (k2 * t)
                     + b * k2 / (k2 - k1) * (exp (k2 * t) * exp (- k1 * t)))
              - (a * 1 + b * k2 / (k2 - k1) * 1)))
    with ((a + b * k2 / (k2 - k1) * exp (- k1 * t))
            * (exp (- k2 * t) * exp (k2 * t))
          + (y 0 - a - b * k2 / (k2 - k1)) * exp (- k2 * t)) by ring.
  rewrite exp_cancel. ring.
Qed.

(* 5. 連続回路: 槽1の出力がそのまま槽2の入力になる *)
Theorem two_stage_chain :
  forall (k1 k2 c : R) (y1 y2 : R -> R),
    k1 <> k2 ->
    (forall t, derivable_pt_lim y1 t (k1 * (c - y1 t))) ->
    (forall t, derivable_pt_lim y2 t (k2 * (y1 t - y2 t))) ->
    forall t, y2 t = c + (y1 0 - c) * k2 / (k2 - k1) * exp (- k1 * t)
                     + (y2 0 - c - (y1 0 - c) * k2 / (k2 - k1)) * exp (- k2 * t).
Proof.
  intros k1 k2 c y1 y2 Hne H1 H2.
  apply (relax_exp_input k1 k2 c (y1 0 - c) y2 Hne).
  intro s.
  rewrite <- (relax_constant_input k1 c y1 H1 s).
  apply H2.
Qed.

Print Assumptions forced_relax_unique.
Print Assumptions forced_relax_exists.
Print Assumptions relax_constant_input.
Print Assumptions relax_exp_input.
Print Assumptions two_stage_chain.
