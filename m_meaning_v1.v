(* m_meaning_v1.v (2026-12-28)  実行前
   5: 意味の割当 (弦 / 両端短絡の無損失線路)。下位: C, B
   物理法則 (mu u_tt = T u_xx, L'C' v_tt = v_xx) は外部供給。導出していない。実証HOLD *)
Require Import Reals ZArith List Lra Lia.
Require Import b_eigenvalue_v1 r070_orthogonality_v1 c_finite_mode_v1.
Import ListNotations.
Open Scope R_scope.

(* ---- 係数の対応: inert * u_tt = stiff * u_xx ---- *)
Definition speed (stiff inert : R) : R := sqrt (stiff / inert).

Lemma speed_sq : forall s i, 0 < s -> 0 < i -> speed s i * speed s i = s / i.
Proof.
  intros s i Hs Hi. unfold speed. apply sqrt_sqrt.
  apply Rlt_le, Rdiv_lt_0_compat; assumption.
Qed.

Lemma speed_pos : forall s i, 0 < s -> 0 < i -> 0 < speed s i.
Proof.
  intros s i Hs Hi. apply sqrt_lt_R0, Rdiv_lt_0_compat; assumption.
Qed.

Theorem m_law :
  forall (s i L : R) (l : list cmode) (x t : R), 0 < s -> 0 < i ->
    i * cutt L (speed s i) l x t = s * cuxx L (speed s i) l x t.
Proof.
  intros s i L l x t Hs Hi.
  destruct (c_is_solution L (speed s i) l x t) as (_ & _ & _ & _ & E).
  rewrite E. rewrite speed_sq by assumption. field; lra.
Qed.

(* 弦: u は変位[m], s = 張力, i = 線密度 *)
Theorem m_string_law :
  forall (Tn mu L : R) (l : list cmode) (x t : R), 0 < Tn -> 0 < mu ->
    mu * cutt L (speed Tn mu) l x t = Tn * cuxx L (speed Tn mu) l x t.
Proof. intros. apply m_law; assumption. Qed.

(* 線路: u は線間電圧[V], L1 = 単位長インダクタンス, C1 = 単位長容量 *)
Theorem m_line_law :
  forall (L1 C1 L : R) (l : list cmode) (x t : R), 0 < L1 -> 0 < C1 ->
    (L1 * C1) * cutt L (speed 1 (L1 * C1)) l x t
    = cuxx L (speed 1 (L1 * C1)) l x t.
Proof.
  intros L1 C1 L l x t H1 H2.
  assert (H : 0 < L1 * C1) by (apply Rmult_lt_0_compat; assumption).
  rewrite (m_law 1 (L1 * C1) L l x t Rlt_0_1 H). ring.
Qed.

(* ---- 合成条件: 端の条件 ---- *)
Inductive endc := Fixed | Free.

Definition end_ok (e : endc) (L c : R) (l : list cmode) (x t : R) : Prop :=
  match e with
  | Fixed => cu L c l x t = 0
  | Free => cux L c l x t = 0
  end.

(* C の全ての有限モードが端条件を満たすのは、両端固定のときに限る *)
Theorem m_composition :
  forall (e0 e1 : endc) (L c : R), 0 < L ->
    ((forall l t, end_ok e0 L c l 0 t /\ end_ok e1 L c l L t)
     <-> (e0 = Fixed /\ e1 = Fixed)).
Proof.
  intros e0 e1 L c HL. split.
  - intro H.
    set (m1 := {| mn := 1%nat; ma := 1; mb := 0 |}).
    destruct (H [m1] 0) as [H0 H1].
    assert (Hk : 0 < kn L 1).
    { unfold kn. apply Rdiv_lt_0_compat; [ | exact HL].
      apply Rmult_lt_0_compat; [apply lt_0_INR; lia | apply PI_RGT_0]. }
    assert (Htf : tf L c m1 0 = 1).
    { unfold tf, m1. cbn [mn ma mb]. rewrite Rmult_0_r, cos_0, sin_0. ring. }
    assert (Hn : mn m1 = 1%nat) by reflexivity.
    split.
    + destruct e0; [reflexivity | exfalso].
      cbn [end_ok] in H0. unfold cux, lsum in H0. cbn [fold_right] in H0.
      rewrite Hn, Htf, Rmult_0_r, cos_0 in H0. lra.
    + destruct e1; [reflexivity | exfalso].
      cbn [end_ok] in H1. unfold cux, lsum in H1. cbn [fold_right] in H1.
      rewrite Hn, Htf in H1.
      replace (kn L 1 * L) with PI in H1
        by (unfold kn; simpl INR; field; lra).
      rewrite cos_PI in H1. lra.
  - intros [E0 E1] l t. subst e0 e1. cbn [end_ok].
    apply c_boundary. exact HL.
Qed.

(* ---- 物理側からの演繹: 固有振動数 (B を使う) ---- *)
Theorem m_frequency :
  forall (s i L w : R) (y y1 y2 : R -> R),
    0 < s -> 0 < i -> 0 < L -> 0 < w ->
    (forall x, derivable_pt_lim y x (y1 x)) ->
    (forall x, derivable_pt_lim y1 x (y2 x)) ->
    (forall x, i * (- (w * w) * y x) = s * y2 x) ->
    y 0 = 0 -> y L = 0 -> (exists x, y x <> 0) ->
    exists n : nat, (1 <= n)%nat /\ w = INR n * PI / L * speed s i.
Proof.
  intros s i L w y y1 y2 Hs Hi HL Hw H1 H2 H3 H4 H5 H6.
  set (lam := i * (w * w) / s).
  assert (H2' : forall x, derivable_pt_lim y1 x (- lam * y x)).
  { intro x. refine (deq _ _ _ _ (H2 x) _).
    apply Rmult_eq_reg_l with s; [ | lra].
    rewrite <- H3. unfold lam. field; lra. }
  destruct (b_fixed_fixed_necessity L lam y y1 HL H1 H2' H4 H5 H6)
    as [n [Hn Hl]].
  exists n. split; [exact Hn | ].
  assert (Hk : 0 < INR n * PI / L).
  { apply Rdiv_lt_0_compat; [ | exact HL].
    apply Rmult_lt_0_compat; [apply lt_0_INR; lia | apply PI_RGT_0]. }
  apply Rsqr_inj.
  - lra.
  - apply Rlt_le, Rmult_lt_0_compat; [exact Hk | apply speed_pos; assumption].
  - unfold Rsqr. transitivity (lam * (s / i)).
    + unfold lam. field; lra.
    + rewrite Hl. rewrite <- speed_sq by assumption. ring.
Qed.

(* ---- 次元の検査 (質量, 長さ, 時間, 電流 の指数) ---- *)
Record dim := mkd { dm : Z; dl : Z; dt : Z; di : Z }.
Definition dmul (a b : dim) :=
  mkd (dm a + dm b)%Z (dl a + dl b)%Z (dt a + dt b)%Z (di a + di b)%Z.
Definition ddiv (a b : dim) :=
  mkd (dm a - dm b)%Z (dl a - dl b)%Z (dt a - dt b)%Z (di a - di b)%Z.

Definition dlen := mkd 0%Z 1%Z 0%Z 0%Z.
Definition dsec := mkd 0%Z 0%Z 1%Z 0%Z.
Definition dnone := mkd 0%Z 0%Z 0%Z 0%Z.
Definition dvel := mkd 0%Z 1%Z (-1)%Z 0%Z.
Definition dtension := mkd 1%Z 1%Z (-2)%Z 0%Z.
Definition dlindens := mkd 1%Z (-1)%Z 0%Z 0%Z.
Definition dindl := mkd 1%Z 1%Z (-2)%Z (-2)%Z.
Definition dcapl := mkd (-1)%Z (-3)%Z 4%Z 2%Z.

Lemma dim_speed_string : dmul dvel dvel = ddiv dtension dlindens.
Proof. reflexivity. Qed.

Lemma dim_speed_line : dmul (dmul dvel dvel) (dmul dindl dcapl) = dnone.
Proof. reflexivity. Qed.

(* u の次元 U は何でもよい: 次元検査では変位と電圧を区別できない *)
Lemma dim_law_string : forall U : dim,
  dmul dlindens (ddiv U (dmul dsec dsec))
  = dmul dtension (ddiv U (dmul dlen dlen)).
Proof.
  intros [a b c d]. unfold dmul, ddiv, dlindens, dtension, dsec, dlen.
  cbn [dm dl dt di]. f_equal; lia.
Qed.

Lemma dim_law_line : forall U : dim,
  dmul (dmul dindl dcapl) (ddiv U (dmul dsec dsec))
  = ddiv U (dmul dlen dlen).
Proof.
  intros [a b c d]. unfold dmul, ddiv, dindl, dcapl, dsec, dlen.
  cbn [dm dl dt di]. f_equal; lia.
Qed.

Print Assumptions m_string_law.
Print Assumptions m_line_law.
Print Assumptions m_composition.
Print Assumptions m_frequency.
