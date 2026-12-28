(* u_uniqueness_v1.v (2026-12-28)  実行前
   C の一意性。下位: c_finite_mode_v1, h009_affine_supplement_v2
   方法: 特性線 (エネルギー積分ではない。凍結側 B_path2 と同じ考え方)
   仮定: w_t, w_x, w が全微分可能, 混合偏微分は共通の wxt, 方程式は全平面 *)
Require Import Reals ZArith List Lra Lia.
Require Import h009_affine_supplement_v2 b_eigenvalue_v1 r070_orthogonality_v1
  c_finite_mode_v1.
Import ListNotations.
Open Scope R_scope.

(* 2変数の全微分可能性 *)
Definition tdiff (f fx ft : R -> R -> R) : Prop :=
  forall x t eps, 0 < eps -> exists d, 0 < d /\
    forall h k, Rabs h < d -> Rabs k < d ->
      Rabs (f (x + h) (t + k) - f x t - (fx x t * h + ft x t * k))
      <= eps * (Rabs h + Rabs k).

Lemma tdiff_line :
  forall (f fx ft : R -> R -> R) (x0 t0 a b s : R), tdiff f fx ft ->
    derivable_pt_lim (fun r => f (x0 + a * r) (t0 + b * r)) s
      (fx (x0 + a * s) (t0 + b * s) * a + ft (x0 + a * s) (t0 + b * s) * b).
Proof.
  intros f fx ft x0 t0 a b s H eps He.
  set (M := Rabs a + Rabs b + 1).
  assert (Pa := Rabs_pos a). assert (Pb := Rabs_pos b).
  assert (HM : 0 < M) by (unfold M; lra).
  assert (He' : 0 < eps / (2 * M)) by (apply Rdiv_lt_0_compat; lra).
  destruct (H (x0 + a * s) (t0 + b * s) _ He') as [d [Hd Hb]].
  assert (Hdm : 0 < d / M) by (apply Rdiv_lt_0_compat; lra).
  exists (mkposreal _ Hdm). intros h Hh Hlt. cbn [pos] in Hlt. cbv beta.
  assert (Ph : 0 < Rabs h) by (apply Rabs_pos_lt; exact Hh).
  assert (HMh : M * Rabs h < d).
  { apply Rlt_le_trans with (M * (d / M)).
    - apply Rmult_lt_compat_l; assumption.
    - right. field; lra. }
  assert (Ha : Rabs (a * h) < d).
  { rewrite Rabs_mult. apply Rle_lt_trans with (M * Rabs h); [ | exact HMh].
    apply Rmult_le_compat_r; [lra | unfold M; lra]. }
  assert (Hbb : Rabs (b * h) < d).
  { rewrite Rabs_mult. apply Rle_lt_trans with (M * Rabs h); [ | exact HMh].
    apply Rmult_le_compat_r; [lra | unfold M; lra]. }
  specialize (Hb _ _ Ha Hbb).
  replace (x0 + a * s + a * h) with (x0 + a * (s + h)) in Hb by ring.
  replace (t0 + b * s + b * h) with (t0 + b * (s + h)) in Hb by ring.
  set (D := f (x0 + a * (s + h)) (t0 + b * (s + h))
            - f (x0 + a * s) (t0 + b * s)) in *.
  set (l := fx (x0 + a * s) (t0 + b * s) * a
            + ft (x0 + a * s) (t0 + b * s) * b).
  replace (fx (x0 + a * s) (t0 + b * s) * (a * h)
           + ft (x0 + a * s) (t0 + b * s) * (b * h)) with (l * h) in Hb
    by (unfold l; ring).
  assert (Hb2 : Rabs (D - l * h) <= eps / 2 * Rabs h).
  { apply Rle_trans with (1 := Hb). rewrite !Rabs_mult.
    apply Rle_trans with (eps / (2 * M) * (M * Rabs h)).
    - apply Rmult_le_compat_l; [lra | ].
      unfold M. rewrite !Rmult_plus_distr_r. lra.
    - right. field; lra. }
  replace (D / h - l) with ((D - l * h) / h) by (field; exact Hh).
  apply Rmult_lt_reg_r with (Rabs h); [exact Ph | ].
  rewrite <- Rabs_mult.
  replace ((D - l * h) / h * h) with (D - l * h) by (field; exact Hh).
  apply Rle_lt_trans with (1 := Hb2).
  apply Rmult_lt_compat_r; lra.
Qed.

(* ---- 小さな補題 ---- *)
Lemma deriv_locally_zero :
  forall (g : R -> R) (x d : R), 0 < d ->
    (forall r, Rabs (r - x) < d -> g r = 0) -> derivable_pt_lim g x 0.
Proof.
  intros g x d Hd H eps He. exists (mkposreal d Hd). intros h Hh Hlt.
  cbn [pos] in Hlt.
  rewrite (H (x + h)) by (replace (x + h - x) with h by ring; exact Hlt).
  rewrite (H x) by (unfold Rminus; rewrite Rplus_opp_r, Rabs_R0; exact Hd).
  replace ((0 - 0) / h - 0) with 0 by (field; exact Hh).
  rewrite Rabs_R0. exact He.
Qed.

Lemma isolated_zero :
  forall (g : R -> R) (a : R), continuity_pt g a ->
    (forall d, 0 < d -> exists y, y <> a /\ Rabs (y - a) < d /\ g y = 0) ->
    g a = 0.
Proof.
  intros g a Hc H. destruct (Req_dec (g a) 0) as [E | N]; [exact E | exfalso].
  assert (He : Rabs (g a) > 0) by (apply Rabs_pos_lt; exact N).
  unfold continuity_pt, continue_in, limit1_in, limit_in in Hc.
  destruct (Hc (Rabs (g a)) He) as [alp [Ha Hc']].
  destruct (H alp Ha) as [y [Hne [Hy Hg]]].
  assert (Hd : Rabs (g y - g a) < Rabs (g a)).
  { apply (Hc' y). split; [split; [exact I | congruence] | exact Hy]. }
  rewrite Hg in Hd.
  rewrite Rminus_0_l, Rabs_Ropp in Hd. lra.
Qed.

(* ---- 波動方程式の一意性 ---- *)
Theorem wave_unique_zero :
  forall (L c : R) (w wx wt wxx wxt wtt : R -> R -> R),
    0 < L -> 0 < c ->
    tdiff w wx wt -> tdiff wx wxx wxt -> tdiff wt wxt wtt ->
    (forall x t, wtt x t = c * c * wxx x t) ->
    (forall t, w 0 t = 0 /\ w L t = 0) ->
    (forall x, 0 <= x <= L -> w x 0 = 0 /\ wt x 0 = 0) ->
    forall x t, 0 <= x <= L -> w x t = 0.
Proof.
  intros L c w wx wt wxx wxt wtt HL Hc Hw Hwx Hwt Heq Hbc Hic.
  set (P := fun z => wt (0 + 1 * z) (0 + 0 * z) - c * wx (0 + 1 * z) (0 + 0 * z)).
  set (Q := fun z => wt (0 + 1 * z) (0 + 0 * z) + c * wx (0 + 1 * z) (0 + 0 * z)).
  assert (TP : forall x t, wt x t - c * wx x t = P (x - c * t)).
  { intros x t.
    pose (g := fun r => wt (x - c * t + c * r) (0 + 1 * r)
                        - c * wx (x - c * t + c * r) (0 + 1 * r)).
    assert (D : forall r, derivable_pt_lim g r 0).
    { intro r.
      refine (deq _ _ _ _ (derivable_pt_lim_minus _ _ _ _ _
        (tdiff_line wt wxt wtt (x - c * t) 0 c 1 r Hwt)
        (derivable_pt_lim_scal _ c _ _
           (tdiff_line wx wxx wxt (x - c * t) 0 c 1 r Hwx))) _).
      rewrite Heq. ring. }
    pose proof (zero_derivative_constant g D t 0) as E.
    assert (A : g t = wt x t - c * wx x t).
    { unfold g. replace (x - c * t + c * t) with x by ring.
      replace (0 + 1 * t) with t by ring. reflexivity. }
    assert (B : g 0 = P (x - c * t)).
    { unfold g, P.
      replace (x - c * t + c * 0) with (0 + 1 * (x - c * t)) by ring.
      replace (0 + 1 * 0) with (0 + 0 * (x - c * t)) by ring. reflexivity. }
    rewrite A, B in E. exact E. }
  assert (TQ : forall x t, wt x t + c * wx x t = Q (x + c * t)).
  { intros x t.
    pose (g := fun r => wt (x + c * t + - c * r) (0 + 1 * r)
                        + c * wx (x + c * t + - c * r) (0 + 1 * r)).
    assert (D : forall r, derivable_pt_lim g r 0).
    { intro r.
      refine (deq _ _ _ _ (derivable_pt_lim_plus _ _ _ _ _
        (tdiff_line wt wxt wtt (x + c * t) 0 (- c) 1 r Hwt)
        (derivable_pt_lim_scal _ c _ _
           (tdiff_line wx wxx wxt (x + c * t) 0 (- c) 1 r Hwx))) _).
      rewrite Heq. ring. }
    pose proof (zero_derivative_constant g D t 0) as E.
    assert (A : g t = wt x t + c * wx x t).
    { unfold g. replace (x + c * t + - c * t) with x by ring.
      replace (0 + 1 * t) with t by ring. reflexivity. }
    assert (B : g 0 = Q (x + c * t)).
    { unfold g, Q.
      replace (x + c * t + - c * 0) with (0 + 1 * (x + c * t)) by ring.
      replace (0 + 1 * 0) with (0 + 0 * (x + c * t)) by ring. reflexivity. }
    rewrite A, B in E. exact E. }
  (* 端で w_t = 0 *)
  assert (Ht0 : forall x, (forall t, w x t = 0) -> forall t, wt x t = 0).
  { intros x Hx t.
    pose proof (tdiff_line w wx wt x 0 0 1 t Hw) as D1.
    assert (D0 : derivable_pt_lim (fun r => w (x + 0 * r) (0 + 1 * r)) t 0).
    { apply (deriv_locally_zero _ t 1 Rlt_0_1). intros r _. cbv beta.
      replace (x + 0 * r) with x by ring. apply Hx. }
    pose proof (uniqueness_limite _ _ _ _ D1 D0) as E.
    replace (x + 0 * t) with x in E by ring.
    replace (0 + 1 * t) with t in E by ring. lra. }
  assert (R0 : forall s, P (- s) + Q s = 0).
  { intro s.
    pose proof (TP 0 (s / c)) as A. pose proof (TQ 0 (s / c)) as B.
    replace (0 - c * (s / c)) with (- s) in A by (field; lra).
    replace (0 + c * (s / c)) with s in B by (field; lra).
    rewrite (Ht0 0 (fun t => proj1 (Hbc t))) in A, B. lra. }
  assert (RL : forall s, P (L - s) + Q (L + s) = 0).
  { intro s.
    pose proof (TP L (s / c)) as A. pose proof (TQ L (s / c)) as B.
    replace (L - c * (s / c)) with (L - s) in A by (field; lra).
    replace (L + c * (s / c)) with (L + s) in B by (field; lra).
    rewrite (Ht0 L (fun t => proj2 (Hbc t))) in A, B. lra. }
  assert (Per : forall z, Q (z + 2 * L) = Q z).
  { intro z. pose proof (RL (L + z)) as A. pose proof (R0 z) as B.
    replace (L - (L + z)) with (- z) in A by ring.
    replace (L + (L + z)) with (z + 2 * L) in A by ring. lra. }
  (* 内部の初期値 *)
  assert (Init : forall z, 0 < z < L -> P z = 0 /\ Q z = 0).
  { intros z Hz.
    destruct Hz as [Hz1 Hz2].
    assert (Ht : wt z 0 = 0) by (apply Hic; split; lra).
    assert (Hx : wx z 0 = 0).
    { pose proof (tdiff_line w wx wt 0 0 1 0 z Hw) as D1.
      assert (D0 : derivable_pt_lim (fun r => w (0 + 1 * r) (0 + 0 * r)) z 0).
      { apply (deriv_locally_zero _ z (Rmin z (L - z))).
        - apply Rmin_glb_lt; lra.
        - intros r Hr.
          assert (M1 := Rmin_l z (L - z)). assert (M2 := Rmin_r z (L - z)).
          destruct (Rabs_def2 _ _ (Rlt_le_trans _ _ _ Hr M1)) as [U1 U2].
          destruct (Rabs_def2 _ _ (Rlt_le_trans _ _ _ Hr M2)) as [V1 V2].
          cbv beta. replace (0 + 1 * r) with r by ring.
          replace (0 + 0 * r) with 0 by ring. apply Hic. split; lra. }
      pose proof (uniqueness_limite _ _ _ _ D1 D0) as E.
      replace (0 + 1 * z) with z in E by ring.
      replace (0 + 0 * z) with 0 in E by ring. lra. }
    unfold P, Q.
    replace (0 + 1 * z) with z by ring.
    replace (0 + 0 * z) with 0 by ring.
    rewrite Ht, Hx. split; ring. }
  assert (Qc : forall z, continuity_pt Q z).
  { intro z. apply derivable_continuous_pt. unfold Q.
    eexists.
    exact (derivable_pt_lim_plus _ _ _ _ _
             (tdiff_line wt wxt wtt 0 0 1 0 z Hwt)
             (derivable_pt_lim_scal _ c _ _
                (tdiff_line wx wxx wxt 0 0 1 0 z Hwx))). }
  assert (Open1 : forall z, 0 < z < L -> Q z = 0) by (intros; apply Init; assumption).
  assert (Open2 : forall z, - L < z < 0 -> Q z = 0).
  { intros z [Hz1 Hz2]. pose proof (R0 z) as A.
    assert (B : P (- z) = 0) by (apply Init; split; lra). lra. }
  assert (Base : forall z, - L <= z <= L -> Q z = 0).
  { intros z [Hz1 Hz2].
    destruct (Req_dec z (- L)) as [E1 | N1].
    { apply isolated_zero; [apply Qc | ]. intros d Hd.
      assert (M1 := Rmin_l d L). assert (M2 := Rmin_r d L).
      assert (M0 : 0 < Rmin d L) by (apply Rmin_glb_lt; lra).
      exists (- L + Rmin d L / 2). split; [lra | split].
      - apply Rabs_def1; lra.
      - apply Open2. split; lra. }
    destruct (Req_dec z 0) as [E2 | N2].
    { apply isolated_zero; [apply Qc | ]. intros d Hd.
      assert (M1 := Rmin_l d L). assert (M2 := Rmin_r d L).
      assert (M0 : 0 < Rmin d L) by (apply Rmin_glb_lt; lra).
      exists (Rmin d L / 2). split; [lra | split].
      - apply Rabs_def1; lra.
      - apply Open1. split; lra. }
    destruct (Req_dec z L) as [E3 | N3].
    { apply isolated_zero; [apply Qc | ]. intros d Hd.
      assert (M1 := Rmin_l d L). assert (M2 := Rmin_r d L).
      assert (M0 : 0 < Rmin d L) by (apply Rmin_glb_lt; lra).
      exists (L - Rmin d L / 2). split; [lra | split].
      - apply Rabs_def1; lra.
      - apply Open1. split; lra. }
    destruct (Rlt_le_dec 0 z) as [G | G].
    - apply Open1. split; lra.
    - apply Open2. split; lra. }
  assert (Ind : forall n z,
             - L - INR n * (2 * L) <= z <= L + INR n * (2 * L) -> Q z = 0).
  { induction n as [| n IH]; intros z [Hz1 Hz2].
    - apply Base. simpl INR in Hz1, Hz2. split; lra.
    - rewrite S_INR in Hz1, Hz2.
      assert (Hnn : 0 <= INR n * (2 * L))
        by (apply Rmult_le_pos; [apply pos_INR | lra]).
      destruct (Rlt_le_dec L z) as [G | G].
      + pose proof (Per (z - 2 * L)) as E.
        replace (z - 2 * L + 2 * L) with z in E by ring.
        rewrite E. apply IH. split; lra.
      + destruct (Rlt_le_dec z (- L)) as [G2 | G2].
        * rewrite <- (Per z). apply IH. split; lra.
        * apply Base. split; lra. }
  assert (Qz : forall z, Q z = 0).
  { intro z.
    set (r := Rabs z / (2 * L)).
    assert (Hr : 0 <= r).
    { unfold r, Rdiv. apply Rmult_le_pos; [apply Rabs_pos | ].
      apply Rlt_le, Rinv_0_lt_compat. lra. }
    destruct (archimed r) as [A1 _].
    assert (Hu : (0 <= up r)%Z) by (apply le_IZR; lra).
    apply (Ind (Z.to_nat (up r))).
    rewrite INR_IZR_INZ, Z2Nat.id by exact Hu.
    assert (Hz : Rabs z <= IZR (up r) * (2 * L)).
    { apply Rle_trans with (r * (2 * L)).
      - right. unfold r. field; lra.
      - apply Rmult_le_compat_r; lra. }
    assert (Z1 := Rle_abs z). assert (Z2 := Rle_abs (- z)).
    rewrite Rabs_Ropp in Z2. split; lra. }
  assert (Pz : forall z, P z = 0).
  { intro z. pose proof (R0 (- z)) as A.
    rewrite Ropp_involutive in A. rewrite Qz in A. lra. }
  assert (Wt : forall x t, wt x t = 0).
  { intros x t. pose proof (TP x t) as A. pose proof (TQ x t) as B.
    rewrite Pz in A. rewrite Qz in B. lra. }
  intros x t Hx.
  pose (g := fun r => w (x + 0 * r) (0 + 1 * r)).
  assert (D : forall r, derivable_pt_lim g r 0).
  { intro r. refine (deq _ _ _ _ (tdiff_line w wx wt x 0 0 1 r Hw) _).
    rewrite Wt. ring. }
  pose proof (zero_derivative_constant g D t 0) as E. unfold g in E.
  replace (x + 0 * t) with x in E by ring.
  replace (x + 0 * 0) with x in E by ring.
  replace (0 + 1 * t) with t in E by ring.
  replace (0 + 1 * 0) with 0 in E by ring.
  rewrite E. apply Hic. exact Hx.
Qed.

(* ---- 全微分可能性の合成 ---- *)
Lemma tdiff_plus :
  forall f fx ft g gx gt, tdiff f fx ft -> tdiff g gx gt ->
    tdiff (fun x t => f x t + g x t) (fun x t => fx x t + gx x t)
          (fun x t => ft x t + gt x t).
Proof.
  intros f fx ft g gx gt Hf Hg x t eps He.
  assert (He2 : 0 < eps / 2) by lra.
  destruct (Hf x t _ He2) as [d1 [D1 B1]].
  destruct (Hg x t _ He2) as [d2 [D2 B2]].
  exists (Rmin d1 d2). split; [apply Rmin_glb_lt; assumption | ].
  intros h k Hh Hk. cbv beta.
  assert (M1 := Rmin_l d1 d2). assert (M2 := Rmin_r d1 d2).
  specialize (B1 h k (Rlt_le_trans _ _ _ Hh M1) (Rlt_le_trans _ _ _ Hk M1)).
  specialize (B2 h k (Rlt_le_trans _ _ _ Hh M2) (Rlt_le_trans _ _ _ Hk M2)).
  replace (f (x + h) (t + k) + g (x + h) (t + k) - (f x t + g x t)
           - ((fx x t + gx x t) * h + (ft x t + gt x t) * k))
    with ((f (x + h) (t + k) - f x t - (fx x t * h + ft x t * k))
          + (g (x + h) (t + k) - g x t - (gx x t * h + gt x t * k))) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _). lra.
Qed.

Lemma tdiff_minus :
  forall f fx ft g gx gt, tdiff f fx ft -> tdiff g gx gt ->
    tdiff (fun x t => f x t - g x t) (fun x t => fx x t - gx x t)
          (fun x t => ft x t - gt x t).
Proof.
  intros f fx ft g gx gt Hf Hg x t eps He.
  assert (He2 : 0 < eps / 2) by lra.
  destruct (Hf x t _ He2) as [d1 [D1 B1]].
  destruct (Hg x t _ He2) as [d2 [D2 B2]].
  exists (Rmin d1 d2). split; [apply Rmin_glb_lt; assumption | ].
  intros h k Hh Hk. cbv beta.
  assert (M1 := Rmin_l d1 d2). assert (M2 := Rmin_r d1 d2).
  specialize (B1 h k (Rlt_le_trans _ _ _ Hh M1) (Rlt_le_trans _ _ _ Hk M1)).
  specialize (B2 h k (Rlt_le_trans _ _ _ Hh M2) (Rlt_le_trans _ _ _ Hk M2)).
  replace (f (x + h) (t + k) - g (x + h) (t + k) - (f x t - g x t)
           - ((fx x t - gx x t) * h + (ft x t - gt x t) * k))
    with ((f (x + h) (t + k) - f x t - (fx x t * h + ft x t * k))
          + - (g (x + h) (t + k) - g x t - (gx x t * h + gt x t * k))) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp. lra.
Qed.

Lemma lin_bound :
  forall (A : R -> R) (x a : R), derivable_pt_lim A x a ->
    forall eps, 0 < eps -> exists d, 0 < d /\
      forall h, Rabs h < d -> Rabs (A (x + h) - A x - a * h) <= eps * Rabs h.
Proof.
  intros A x a H eps He. destruct (H eps He) as [d Hd].
  exists d. split; [apply cond_pos | ]. intros h Hh.
  destruct (Req_dec h 0) as [E | N].
  - subst h. rewrite Rplus_0_r.
    replace (A x - A x - a * 0) with 0 by ring. rewrite !Rabs_R0. lra.
  - specialize (Hd h N Hh).
    replace (A (x + h) - A x - a * h)
      with (((A (x + h) - A x) / h - a) * h) by (field; exact N).
    rewrite Rabs_mult. apply Rmult_le_compat_r; [apply Rabs_pos | lra].
Qed.

Lemma tdiff_prod :
  forall (A A' B B' : R -> R),
    (forall x, derivable_pt_lim A x (A' x)) ->
    (forall t, derivable_pt_lim B t (B' t)) ->
    tdiff (fun x t => A x * B t) (fun x t => A' x * B t)
          (fun x t => A x * B' t).
Proof.
  intros A A' B B' HA HB x t eps He.
  set (M1 := Rabs (B t) + 1). set (M2 := Rabs (A' x) + 1).
  set (M3 := Rabs (A x) + 1). set (K := Rabs (B' t) + 1).
  assert (P1 : 0 < M1) by (unfold M1; assert (Q := Rabs_pos (B t)); lra).
  assert (P2 : 0 < M2) by (unfold M2; assert (Q := Rabs_pos (A' x)); lra).
  assert (P3 : 0 < M3) by (unfold M3; assert (Q := Rabs_pos (A x)); lra).
  assert (PK : 0 < K) by (unfold K; assert (Q := Rabs_pos (B' t)); lra).
  set (e1 := eps / (2 * M1)). set (e2 := eps / (2 * M2)). set (e3 := eps / M3).
  assert (E1 : 0 < e1) by (apply Rdiv_lt_0_compat; lra).
  assert (E2 : 0 < e2) by (apply Rdiv_lt_0_compat; lra).
  assert (E3 : 0 < e3) by (apply Rdiv_lt_0_compat; lra).
  set (m := Rmin e2 1).
  assert (Pm : 0 < m) by (apply Rmin_glb_lt; lra).
  destruct (lin_bound A x (A' x) (HA x) e1 E1) as [d1 [D1 B1]].
  destruct (lin_bound B t (B' t) (HB t) e3 E3) as [d2 [D2 B2]].
  destruct (lin_bound B t (B' t) (HB t) 1 Rlt_0_1) as [d3 [D3 B3]].
  assert (D4 : 0 < m / K) by (apply Rdiv_lt_0_compat; lra).
  set (d := Rmin d1 (Rmin d2 (Rmin d3 (m / K)))).
  exists d. split; [unfold d; repeat apply Rmin_glb_lt; assumption | ].
  intros h k Hh Hk. cbv beta.
  assert (L1 : d <= d1) by apply Rmin_l.
  assert (L2 : d <= d2).
  { unfold d. eapply Rle_trans; [apply Rmin_r | apply Rmin_l]. }
  assert (L3 : d <= d3).
  { unfold d. eapply Rle_trans; [apply Rmin_r | ].
    eapply Rle_trans; [apply Rmin_r | apply Rmin_l]. }
  assert (L4 : d <= m / K).
  { unfold d. eapply Rle_trans; [apply Rmin_r | ].
    eapply Rle_trans; [apply Rmin_r | apply Rmin_r]. }
  specialize (B1 h (Rlt_le_trans _ _ _ Hh L1)).
  specialize (B2 k (Rlt_le_trans _ _ _ Hk L2)).
  specialize (B3 k (Rlt_le_trans _ _ _ Hk L3)).
  assert (HdB : Rabs (B (t + k) - B t) < m).
  { apply Rle_lt_trans with (K * Rabs k).
    - replace (B (t + k) - B t)
        with ((B (t + k) - B t - B' t * k) + B' t * k) by ring.
      apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_mult.
      unfold K. rewrite Rmult_plus_distr_r. lra.
    - apply Rlt_le_trans with (K * (m / K)).
      + apply Rmult_lt_compat_l; [lra | ].
        exact (Rlt_le_trans _ _ _ Hk L4).
      + right. field; lra. }
  assert (m1 : m <= e2) by apply Rmin_l.
  assert (m2 : m <= 1) by apply Rmin_r.
  assert (HB1 : Rabs (B (t + k)) <= M1).
  { replace (B (t + k)) with ((B (t + k) - B t) + B t) by ring.
    apply Rle_trans with (1 := Rabs_triang _ _). unfold M1. lra. }
  replace (A (x + h) * B (t + k) - A x * B t - (A' x * B t * h + A x * B' t * k))
    with ((A (x + h) - A x - A' x * h) * B (t + k)
          + (A' x * h) * (B (t + k) - B t)
          + A x * (B (t + k) - B t - B' t * k)) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _).
  apply Rle_trans with
    ((e1 * Rabs h) * M1 + (M2 * Rabs h) * e2 + M3 * (e3 * Rabs k)).
  - apply Rplus_le_compat.
    + apply Rle_trans with (1 := Rabs_triang _ _). apply Rplus_le_compat.
      * rewrite Rabs_mult.
        apply Rmult_le_compat; try apply Rabs_pos; assumption.
      * rewrite !Rabs_mult. apply Rmult_le_compat.
        -- apply Rmult_le_pos; apply Rabs_pos.
        -- apply Rabs_pos.
        -- apply Rmult_le_compat_r; [apply Rabs_pos | unfold M2; lra].
        -- lra.
    + rewrite Rabs_mult.
      apply Rmult_le_compat; try apply Rabs_pos; [unfold M3; lra | assumption].
  - right. unfold e1, e2, e3. field. repeat split; lra.
Qed.

Lemma tdiff_lsum :
  forall (I : Type) (f fx ft : I -> R -> R -> R) (l : list I),
    (forall a, tdiff (f a) (fx a) (ft a)) ->
    tdiff (fun x t => lsum (fun a => f a x t) l)
          (fun x t => lsum (fun a => fx a x t) l)
          (fun x t => lsum (fun a => ft a x t) l).
Proof.
  intros I f fx ft l H. induction l as [| a l IH].
  - intros x t eps He. exists 1. split; [lra | ]. intros h k _ _.
    cbv beta. unfold lsum. simpl.
    replace (0 - 0 - (0 * h + 0 * k)) with 0 by ring. rewrite Rabs_R0.
    apply Rmult_le_pos; [lra | ].
    apply Rplus_le_le_0_compat; apply Rabs_pos.
  - exact (tdiff_plus _ _ _ _ _ _ (H a) IH).
Qed.

(* ---- C の有限モード解への適用 ---- *)
Definition U L c l x t := lsum (fun m => sin (kn L (mn m) * x) * tf L c m t) l.
Definition Ux L c l x t :=
  lsum (fun m => (cos (kn L (mn m) * x) * kn L (mn m)) * tf L c m t) l.
Definition Ut L c l x t :=
  lsum (fun m => sin (kn L (mn m) * x) * tf1 L c m t) l.
Definition Uxx L c l x t :=
  lsum (fun m => ((- sin (kn L (mn m) * x) * kn L (mn m)) * kn L (mn m))
                 * tf L c m t) l.
Definition Uxt L c l x t :=
  lsum (fun m => (cos (kn L (mn m) * x) * kn L (mn m)) * tf1 L c m t) l.
Definition Utt L c l x t :=
  lsum (fun m => sin (kn L (mn m) * x) * tf2 L c m t) l.

Lemma d_tf : forall L c m t, derivable_pt_lim (tf L c m) t (tf1 L c m t).
Proof.
  intros L c m t.
  refine (deq _ _ _ _ (derivable_pt_lim_plus _ _ _ _ _
           (derivable_pt_lim_scal _ (ma m) _ _ (d_cos (om L c (mn m)) t))
           (derivable_pt_lim_scal _ (mb m) _ _ (d_sin (om L c (mn m)) t))) _).
  unfold tf1. ring.
Qed.

Lemma d_tf1 : forall L c m t, derivable_pt_lim (tf1 L c m) t (tf2 L c m t).
Proof.
  intros L c m t.
  refine (deq _ _ _ _ (derivable_pt_lim_plus _ _ _ _ _
           (derivable_pt_lim_scal _ (- (ma m * om L c (mn m))) _ _
              (d_sin (om L c (mn m)) t))
           (derivable_pt_lim_scal _ (mb m * om L c (mn m)) _ _
              (d_cos (om L c (mn m)) t))) _).
  unfold tf2, tf. ring.
Qed.

Lemma d_cos_k : forall k x,
  derivable_pt_lim (fun s => cos (k * s) * k) x ((- sin (k * x) * k) * k).
Proof.
  intros k x.
  exact (d_cmul (fun s => cos (k * s)) x (- sin (k * x) * k) k (d_cos k x)).
Qed.

Lemma U_tdiff : forall L c l,
  tdiff (U L c l) (Ux L c l) (Ut L c l) /\
  tdiff (Ux L c l) (Uxx L c l) (Uxt L c l) /\
  tdiff (Ut L c l) (Uxt L c l) (Utt L c l).
Proof.
  intros L c l. split; [ | split].
  - apply (tdiff_lsum cmode
      (fun m x t => sin (kn L (mn m) * x) * tf L c m t)
      (fun m x t => (cos (kn L (mn m) * x) * kn L (mn m)) * tf L c m t)
      (fun m x t => sin (kn L (mn m) * x) * tf1 L c m t) l).
    intro m.
    exact (tdiff_prod (fun x => sin (kn L (mn m) * x))
             (fun x => cos (kn L (mn m) * x) * kn L (mn m))
             (tf L c m) (tf1 L c m)
             (d_sin (kn L (mn m))) (d_tf L c m)).
  - apply (tdiff_lsum cmode
      (fun m x t => (cos (kn L (mn m) * x) * kn L (mn m)) * tf L c m t)
      (fun m x t => ((- sin (kn L (mn m) * x) * kn L (mn m)) * kn L (mn m))
                    * tf L c m t)
      (fun m x t => (cos (kn L (mn m) * x) * kn L (mn m)) * tf1 L c m t) l).
    intro m.
    exact (tdiff_prod (fun x => cos (kn L (mn m) * x) * kn L (mn m))
             (fun x => (- sin (kn L (mn m) * x) * kn L (mn m)) * kn L (mn m))
             (tf L c m) (tf1 L c m)
             (d_cos_k (kn L (mn m))) (d_tf L c m)).
  - apply (tdiff_lsum cmode
      (fun m x t => sin (kn L (mn m) * x) * tf1 L c m t)
      (fun m x t => (cos (kn L (mn m) * x) * kn L (mn m)) * tf1 L c m t)
      (fun m x t => sin (kn L (mn m) * x) * tf2 L c m t) l).
    intro m.
    exact (tdiff_prod (fun x => sin (kn L (mn m) * x))
             (fun x => cos (kn L (mn m) * x) * kn L (mn m))
             (tf1 L c m) (tf2 L c m)
             (d_sin (kn L (mn m))) (d_tf1 L c m)).
Qed.

Lemma U_cu : forall L c l x t, U L c l x t = cu L c l x t.
Proof. intros. apply lsum_ext. intros m _. cbv beta. ring. Qed.
Lemma Ut_cut : forall L c l x t, Ut L c l x t = cut L c l x t.
Proof. intros. apply lsum_ext. intros m _. cbv beta. ring. Qed.
Lemma U_eq : forall L c l x t, Utt L c l x t = c * c * Uxx L c l x t.
Proof.
  intros L c l x t. unfold Utt, Uxx. rewrite lsum_scal. apply lsum_ext.
  intros m _. unfold tf2, om. ring.
Qed.

(* C: 同じ初期値と両端条件をもつ解は、有限モード解に一致する *)
Theorem c_unique :
  forall (L c : R) (l : list cmode) (w wx wt wxx wxt wtt : R -> R -> R),
    0 < L -> 0 < c ->
    tdiff w wx wt -> tdiff wx wxx wxt -> tdiff wt wxt wtt ->
    (forall x t, wtt x t = c * c * wxx x t) ->
    (forall t, w 0 t = 0 /\ w L t = 0) ->
    (forall x, 0 <= x <= L ->
       w x 0 = cu L c l x 0 /\ wt x 0 = cut L c l x 0) ->
    forall x t, 0 <= x <= L -> w x t = cu L c l x t.
Proof.
  intros L c l w wx wt wxx wxt wtt HL Hc Hw Hwx Hwt Heq Hbc Hic x t Hx.
  destruct (U_tdiff L c l) as (T1 & T2 & T3).
  assert (Hz0 : w x t - U L c l x t = 0).
  { apply (wave_unique_zero L c
             (fun x t => w x t - U L c l x t)
             (fun x t => wx x t - Ux L c l x t)
             (fun x t => wt x t - Ut L c l x t)
             (fun x t => wxx x t - Uxx L c l x t)
             (fun x t => wxt x t - Uxt L c l x t)
             (fun x t => wtt x t - Utt L c l x t) HL Hc).
    - apply tdiff_minus; assumption.
    - apply tdiff_minus; assumption.
    - apply tdiff_minus; assumption.
    - intros y s. cbv beta. rewrite Heq, U_eq. ring.
    - intro s. cbv beta. destruct (Hbc s) as [A B].
      destruct (c_boundary L c l s HL) as [C D].
      rewrite A, B, !U_cu, C, D. split; ring.
    - intros y Hy. cbv beta. destruct (Hic y Hy) as [A B].
      rewrite A, B, U_cu, Ut_cut. split; ring.
    - exact Hx. }
  rewrite U_cu in Hz0. lra.
Qed.

Print Assumptions wave_unique_zero.
Print Assumptions c_unique.
