(* c_finite_mode_v1.v (2026-12-28)  実行前
   C: 有限モード波動解。下位: b_eigenvalue_v1 (B), r070_orthogonality_v1 (R070)
   範囲: 解であること・両端条件・初期値からの係数復元・変数分離解の周期(Bを使用)
   範囲外: C2級全体でのエネルギー一意性 (未証明) *)
Require Import Reals ZArith List Lra Lia.
Require Import h009_affine_supplement_v2 b_eigenvalue_v1 r070_orthogonality_v1.
Import ListNotations.
Open Scope R_scope.

Definition lsum {A : Type} (f : A -> R) (l : list A) : R :=
  fold_right (fun a acc => f a + acc) 0 l.

Lemma lsum_cons : forall (A : Type) (f : A -> R) a l,
  lsum f (a :: l) = f a + lsum f l.
Proof. reflexivity. Qed.

Lemma lsum_ext : forall (A : Type) (f g : A -> R) l,
  (forall a, In a l -> f a = g a) -> lsum f l = lsum g l.
Proof.
  intros A f g l. induction l as [| a l IH]; intro H; [reflexivity | ].
  rewrite !lsum_cons, (H a (or_introl eq_refl)).
  rewrite IH; [reflexivity | intros b Hb; apply H; right; exact Hb].
Qed.

Lemma lsum_zero : forall (A : Type) (f : A -> R) l,
  (forall a, In a l -> f a = 0) -> lsum f l = 0.
Proof.
  intros A f l. induction l as [| a l IH]; intro H; [reflexivity | ].
  rewrite lsum_cons, (H a (or_introl eq_refl)).
  rewrite IH; [ring | intros b Hb; apply H; right; exact Hb].
Qed.

Lemma lsum_scal : forall (A : Type) (k : R) (f : A -> R) l,
  k * lsum f l = lsum (fun a => k * f a) l.
Proof.
  intros A k f l. induction l as [| a l IH].
  - unfold lsum; simpl; ring.
  - rewrite !lsum_cons, <- IH. ring.
Qed.

Lemma lsum_map : forall (A B : Type) (g : A -> B) (f : B -> R) l,
  lsum f (map g l) = lsum (fun a => f (g a)) l.
Proof.
  intros A B g f l. induction l as [| a l IH]; [reflexivity | ].
  cbn [map]. rewrite !lsum_cons, IH. reflexivity.
Qed.

Lemma d_lsum : forall (A : Type) (f : A -> R -> R) (f' : A -> R) l x,
  (forall a, In a l -> derivable_pt_lim (f a) x (f' a)) ->
  derivable_pt_lim (fun t => lsum (fun a => f a t) l) x (lsum f' l).
Proof.
  intros A f f' l x. induction l as [| a l IH]; intro H.
  - exact (derivable_pt_lim_const 0 x).
  - exact (derivable_pt_lim_plus (f a) (fun t => lsum (fun b => f b t) l) x
             (f' a) (lsum f' l) (H a (or_introl eq_refl))
             (IH (fun b Hb => H b (or_intror Hb)))).
Qed.

Lemma d_cmul : forall (f : R -> R) t a k,
  derivable_pt_lim f t a -> derivable_pt_lim (fun s => f s * k) t (a * k).
Proof.
  intros f t a k H.
  refine (deq _ _ _ _ (derivable_pt_lim_mult f (fct_cte k) t a 0 H
                         (derivable_pt_lim_const k t)) _).
  unfold fct_cte. ring.
Qed.

(* ---- 有限モード解 ---- *)
Record cmode := { mn : nat; ma : R; mb : R }.

Definition kn (L : R) (n : nat) : R := INR n * PI / L.
Definition om (L c : R) (n : nat) : R := kn L n * c.

Definition tf (L c : R) (m : cmode) (t : R) : R :=
  ma m * cos (om L c (mn m) * t) + mb m * sin (om L c (mn m) * t).
Definition tf1 (L c : R) (m : cmode) (t : R) : R :=
  (- (ma m * om L c (mn m))) * sin (om L c (mn m) * t)
  + (mb m * om L c (mn m)) * cos (om L c (mn m) * t).
Definition tf2 (L c : R) (m : cmode) (t : R) : R :=
  - (om L c (mn m) * om L c (mn m)) * tf L c m t.

Definition cu L c l x t := lsum (fun m => tf L c m t * sin (kn L (mn m) * x)) l.
Definition cux L c l x t :=
  lsum (fun m => (tf L c m t * kn L (mn m)) * cos (kn L (mn m) * x)) l.
Definition cuxx L c l x t :=
  lsum (fun m => (tf L c m t * kn L (mn m))
                 * (- sin (kn L (mn m) * x) * kn L (mn m))) l.
Definition cut L c l x t := lsum (fun m => tf1 L c m t * sin (kn L (mn m) * x)) l.
Definition cutt L c l x t := lsum (fun m => tf2 L c m t * sin (kn L (mn m) * x)) l.

Theorem c_is_solution :
  forall (L c : R) (l : list cmode) (x t : R),
    derivable_pt_lim (fun s => cu L c l s t) x (cux L c l x t) /\
    derivable_pt_lim (fun s => cux L c l s t) x (cuxx L c l x t) /\
    derivable_pt_lim (fun s => cu L c l x s) t (cut L c l x t) /\
    derivable_pt_lim (fun s => cut L c l x s) t (cutt L c l x t) /\
    cutt L c l x t = c * c * cuxx L c l x t.
Proof.
  intros L c l x t. split; [ | split; [ | split; [ | split ] ] ].
  - apply (d_lsum cmode
             (fun m s => tf L c m t * sin (kn L (mn m) * s))
             (fun m => (tf L c m t * kn L (mn m)) * cos (kn L (mn m) * x)) l x).
    intros m _.
    refine (deq _ _ _ _ (derivable_pt_lim_scal _ (tf L c m t) _ _
                           (d_sin (kn L (mn m)) x)) _).
    ring.
  - apply (d_lsum cmode
             (fun m s => (tf L c m t * kn L (mn m)) * cos (kn L (mn m) * s))
             (fun m => (tf L c m t * kn L (mn m))
                       * (- sin (kn L (mn m) * x) * kn L (mn m))) l x).
    intros m _.
    exact (derivable_pt_lim_scal _ (tf L c m t * kn L (mn m)) _ _
             (d_cos (kn L (mn m)) x)).
  - apply (d_lsum cmode
             (fun m s => tf L c m s * sin (kn L (mn m) * x))
             (fun m => tf1 L c m t * sin (kn L (mn m) * x)) l t).
    intros m _. apply (d_cmul (tf L c m)).
    refine (deq _ _ _ _ (derivable_pt_lim_plus _ _ _ _ _
             (derivable_pt_lim_scal _ (ma m) _ _ (d_cos (om L c (mn m)) t))
             (derivable_pt_lim_scal _ (mb m) _ _ (d_sin (om L c (mn m)) t))) _).
    unfold tf1. ring.
  - apply (d_lsum cmode
             (fun m s => tf1 L c m s * sin (kn L (mn m) * x))
             (fun m => tf2 L c m t * sin (kn L (mn m) * x)) l t).
    intros m _. apply (d_cmul (tf1 L c m)).
    refine (deq _ _ _ _ (derivable_pt_lim_plus _ _ _ _ _
             (derivable_pt_lim_scal _ (- (ma m * om L c (mn m))) _ _
                (d_sin (om L c (mn m)) t))
             (derivable_pt_lim_scal _ (mb m * om L c (mn m)) _ _
                (d_cos (om L c (mn m)) t))) _).
    unfold tf2, tf. ring.
  - unfold cutt, cuxx. rewrite lsum_scal. apply lsum_ext. intros m _.
    unfold tf2, om. ring.
Qed.

Theorem c_boundary :
  forall (L c : R) (l : list cmode) (t : R), 0 < L ->
    cu L c l 0 t = 0 /\ cu L c l L t = 0.
Proof.
  intros L c l t HL. split; apply lsum_zero; intros m _.
  - rewrite Rmult_0_r, sin_0. ring.
  - assert (S : sin (kn L (mn m) * L) = 0).
    { apply sin_eq_0_1. exists (Z.of_nat (mn m)).
      rewrite <- INR_IZR_INZ. unfold kn. field; lra. }
    rewrite S. ring.
Qed.

(* ---- 係数の復元 (R070 を使う) ---- *)
Definition msum (L : R) (l : list (nat * R)) (x : R) : R :=
  lsum (fun p => snd p * smode L (fst p) x) l.
Definition coef (n : nat) (l : list (nat * R)) : R :=
  lsum (fun p => if Nat.eq_dec (fst p) n then snd p else 0) l.

Lemma msum_continuity : forall L l, continuity (msum L l).
Proof.
  intros L l x. apply derivable_continuous_pt.
  exists (lsum (fun p => snd p
            * (cos (INR (fst p) * PI / L * x) * (INR (fst p) * PI / L))) l).
  apply (d_lsum (nat * R)
           (fun p s => snd p * smode L (fst p) s)
           (fun p => snd p
              * (cos (INR (fst p) * PI / L * x) * (INR (fst p) * PI / L))) l x).
  intros p _.
  exact (derivable_pt_lim_scal _ (snd p) _ _ (d_sin (INR (fst p) * PI / L) x)).
Qed.

Lemma msum_prod_continuity : forall L l n,
  continuity (fun x => msum L l x * smode L n x).
Proof.
  intros L l n.
  apply (continuity_mult (msum L l) (smode L n)).
  - apply msum_continuity.
  - intro x. apply derivable_continuous_pt.
    exists (cos (INR n * PI / L * x) * (INR n * PI / L)).
    exact (d_sin (INR n * PI / L) x).
Qed.

Theorem c_projection :
  forall (L : R) (n : nat) (l : list (nat * R))
    (pr : Riemann_integrable (fun x => msum L l x * smode L n x) 0 L),
    0 < L -> (1 <= n)%nat -> (forall p, In p l -> (1 <= fst p)%nat) ->
    RiemannInt pr = L / 2 * coef n l.
Proof.
  intros L n l. induction l as [| p l IH]; intros pr HL Hn Hpos.
  - assert (D : forall x, derivable_pt_lim (fct_cte 0) x
                  (msum L [] x * smode L n x)).
    { intro x. refine (deq _ _ _ _ (derivable_pt_lim_const 0 x) _).
      unfold msum, lsum. simpl. ring. }
    rewrite (ftc _ _ 0 L pr (Rlt_le _ _ HL) D (msum_prod_continuity L [] n)).
    unfold fct_cte, coef, lsum. simpl. ring.
  - assert (pr2 : Riemann_integrable (fun x => msum L l x * smode L n x) 0 L).
    { apply continuity_implies_RiemannInt; [lra | ].
      intros z _. apply msum_prod_continuity. }
    assert (pr1 : Riemann_integrable
                    (fun x => smode L (fst p) x * smode L n x) 0 L)
      by exact (smode_product_integrable L (fst p) n HL).
    assert (pr3 : Riemann_integrable
                    (fun x => msum L l x * smode L n x
                       + snd p * (smode L (fst p) x * smode L n x)) 0 L).
    { apply continuity_implies_RiemannInt; [lra | ].
      intros z _.
      apply (continuity_plus (fun x => msum L l x * smode L n x)
               (mult_real_fct (snd p)
                  (fun x => smode L (fst p) x * smode L n x))).
      - apply msum_prod_continuity.
      - apply continuity_scal. apply smode_product_continuity. }
    assert (E1 : RiemannInt pr = RiemannInt pr3).
    { apply RiemannInt_P18; [lra | ].
      intros x _. unfold msum. rewrite lsum_cons. cbv beta. ring. }
    assert (E2 : RiemannInt pr3 = RiemannInt pr2 + snd p * RiemannInt pr1)
      by (apply RiemannInt_P13; lra).
    rewrite E1, E2.
    rewrite (IH pr2 HL Hn (fun q Hq => Hpos q (or_intror Hq))).
    change (coef n (p :: l))
      with ((if Nat.eq_dec (fst p) n then snd p else 0) + coef n l).
    clear E1 E2 pr3.
    assert (Hm : (1 <= fst p)%nat) by exact (Hpos p (or_introl eq_refl)).
    destruct (Nat.eq_dec (fst p) n) as [E | E].
    + revert pr1. rewrite E. intro pr1.
      rewrite (r070_norm L n pr1 HL Hn). ring.
    + rewrite (r070_orthogonal L (fst p) n pr1 HL Hm Hn E). ring.
Qed.

Lemma coef_absent : forall n l, ~ In n (map fst l) -> coef n l = 0.
Proof.
  intros n l H. apply lsum_zero. intros p Hp.
  destruct (Nat.eq_dec (fst p) n) as [E | E]; [ | reflexivity].
  exfalso. apply H. rewrite <- E. apply in_map. exact Hp.
Qed.

Lemma coef_in : forall n v l,
  NoDup (map fst l) -> In (n, v) l -> coef n l = v.
Proof.
  intros n v l. induction l as [| p l IH]; intros Hnd Hin; [destruct Hin | ].
  cbn [map] in Hnd. apply NoDup_cons_iff in Hnd. destruct Hnd as [Hni Hnd].
  change (coef n (p :: l))
    with ((if Nat.eq_dec (fst p) n then snd p else 0) + coef n l).
  destruct Hin as [E | Hin].
  - subst p. cbn [fst snd] in *.
    rewrite (coef_absent n l Hni).
    destruct (Nat.eq_dec n n) as [_ | N]; [ring | congruence].
  - rewrite (IH Hnd Hin).
    destruct (Nat.eq_dec (fst p) n) as [E | E]; [ | ring].
    exfalso. apply Hni. rewrite E. exact (in_map fst l (n, v) Hin).
Qed.

Lemma cu_t0 : forall L c l x,
  cu L c l x 0 = msum L (map (fun m => (mn m, ma m)) l) x.
Proof.
  intros L c l x. unfold cu, msum. rewrite lsum_map.
  apply lsum_ext. intros m _. unfold tf, smode, kn. cbn [fst snd].
  rewrite !Rmult_0_r, cos_0, sin_0. ring.
Qed.

Lemma cut_t0 : forall L c l x,
  cut L c l x 0 = msum L (map (fun m => (mn m, mb m * om L c (mn m))) l) x.
Proof.
  intros L c l x. unfold cut, msum. rewrite lsum_map.
  apply lsum_ext. intros m _. unfold tf1, smode. cbn [fst snd].
  rewrite !Rmult_0_r, cos_0, sin_0. unfold kn. ring.
Qed.

Theorem c_coefficient_a :
  forall (L c : R) (l : list cmode) (m : cmode)
    (pr : Riemann_integrable (fun x => cu L c l x 0 * smode L (mn m) x) 0 L),
    0 < L -> (forall q, In q l -> (1 <= mn q)%nat) ->
    NoDup (map mn l) -> In m l ->
    RiemannInt pr = L / 2 * ma m.
Proof.
  intros L c l m pr HL Hpos Hnd Hm.
  set (d := map (fun q => (mn q, ma q)) l).
  assert (pr' : Riemann_integrable
                  (fun x => msum L d x * smode L (mn m) x) 0 L).
  { apply continuity_implies_RiemannInt; [lra | ].
    intros z _. apply msum_prod_continuity. }
  assert (E : RiemannInt pr = RiemannInt pr').
  { apply RiemannInt_P18; [lra | ].
    intros x _. unfold d. rewrite cu_t0. reflexivity. }
  rewrite E, (c_projection L (mn m) d pr' HL (Hpos m Hm)).
  - rewrite (coef_in (mn m) (ma m) d); [reflexivity | | ].
    + unfold d. rewrite map_map. exact Hnd.
    + exact (in_map (fun q => (mn q, ma q)) l m Hm).
  - intros p Hp. unfold d in Hp. apply in_map_iff in Hp.
    destruct Hp as [q [Eq Hq]]. subst p. exact (Hpos q Hq).
Qed.

Theorem c_coefficient_b :
  forall (L c : R) (l : list cmode) (m : cmode)
    (pr : Riemann_integrable (fun x => cut L c l x 0 * smode L (mn m) x) 0 L),
    0 < L -> (forall q, In q l -> (1 <= mn q)%nat) ->
    NoDup (map mn l) -> In m l ->
    RiemannInt pr = L / 2 * (mb m * om L c (mn m)).
Proof.
  intros L c l m pr HL Hpos Hnd Hm.
  set (d := map (fun q => (mn q, mb q * om L c (mn q))) l).
  assert (pr' : Riemann_integrable
                  (fun x => msum L d x * smode L (mn m) x) 0 L).
  { apply continuity_implies_RiemannInt; [lra | ].
    intros z _. apply msum_prod_continuity. }
  assert (E : RiemannInt pr = RiemannInt pr').
  { apply RiemannInt_P18; [lra | ].
    intros x _. unfold d. rewrite cut_t0. reflexivity. }
  rewrite E, (c_projection L (mn m) d pr' HL (Hpos m Hm)).
  - rewrite (coef_in (mn m) (mb m * om L c (mn m)) d); [reflexivity | | ].
    + unfold d. rewrite map_map. exact Hnd.
    + exact (in_map (fun q => (mn q, mb q * om L c (mn q))) l m Hm).
  - intros p Hp. unfold d in Hp. apply in_map_iff in Hp.
    destruct Hp as [q [Eq Hq]]. subst p. exact (Hpos q Hq).
Qed.

(* ---- 変数分離解の周期 (B を使う) ---- *)
Lemma osc_unique : forall (k : R) (y v : R -> R), 0 < k ->
  (forall t, derivable_pt_lim y t (v t)) ->
  (forall t, derivable_pt_lim v t (- (k * k) * y t)) ->
  forall t, y t = y 0 * cos (k * t) + v 0 / k * sin (k * t).
Proof.
  intros k y v Hk Hy Hv t.
  set (A := v 0 / k).
  pose (w := fun s => y s - y 0 * cos (k * s) - A * sin (k * s)).
  pose (w1 := fun s => v s - (y 0 * (- k)) * sin (k * s)
                       - (A * k) * cos (k * s)).
  assert (Dw : forall s, derivable_pt_lim w s (w1 s)).
  { intro s.
    refine (deq _ _ _ _ (derivable_pt_lim_minus _ _ _ _ _
              (derivable_pt_lim_minus _ _ _ _ _ (Hy s)
                 (derivable_pt_lim_scal _ (y 0) _ _ (d_cos k s)))
              (derivable_pt_lim_scal _ A _ _ (d_sin k s))) _).
    unfold w1. ring. }
  assert (Dw1 : forall s, derivable_pt_lim w1 s (- (k * k) * w s)).
  { intro s.
    refine (deq _ _ _ _ (derivable_pt_lim_minus _ _ _ _ _
              (derivable_pt_lim_minus _ _ _ _ _ (Hv s)
                 (derivable_pt_lim_scal _ (y 0 * (- k)) _ _ (d_sin k s)))
              (derivable_pt_lim_scal _ (A * k) _ _ (d_cos k s))) _).
    unfold w. ring. }
  assert (HE : forall s, derivable_pt_lim
            (fun r => w1 r * w1 r + (k * k) * (w r * w r)) s 0).
  { intro s.
    refine (deq _ _ _ _ (derivable_pt_lim_plus _ _ _ _ _
              (derivable_pt_lim_mult _ _ _ _ _ (Dw1 s) (Dw1 s))
              (derivable_pt_lim_scal _ (k * k) _ _
                 (derivable_pt_lim_mult _ _ _ _ _ (Dw s) (Dw s)))) _).
    ring. }
  assert (Hw0 : w 0 = 0).
  { unfold w. rewrite Rmult_0_r, cos_0, sin_0. ring. }
  assert (Hw10 : w1 0 = 0).
  { unfold w1. rewrite Rmult_0_r, cos_0, sin_0. unfold A. field; lra. }
  pose proof (zero_derivative_constant _ HE t 0) as E.
  cbv beta in E. rewrite Hw0, Hw10 in E.
  assert (S1 : 0 <= w1 t * w1 t) by exact (Rle_0_sqr (w1 t)).
  destruct (Req_dec (w t) 0) as [W | W].
  - unfold w in W. lra.
  - assert (S2 : 0 < w t * w t) by exact (Rsqr_pos_lt (w t) W).
    assert (S3 : 0 < k * k * (w t * w t)).
    { apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; lra | exact S2]. }
    lra.
Qed.

Record sep := { slam : R; sy : R -> R; sy1 : R -> R;
                sT : R -> R; sT1 : R -> R }.

Definition sep_ok (L c : R) (s : sep) : Prop :=
  (forall x, derivable_pt_lim (sy s) x (sy1 s x)) /\
  (forall x, derivable_pt_lim (sy1 s) x (- slam s * sy s x)) /\
  sy s 0 = 0 /\ sy s L = 0 /\ (exists x, sy s x <> 0) /\
  (forall t, derivable_pt_lim (sT s) t (sT1 s t)) /\
  (forall t, derivable_pt_lim (sT1 s) t (- (c * c * slam s) * sT s t)).

Theorem c_separated_period :
  forall (L c : R) (l : list sep), 0 < L -> 0 < c ->
    (forall s, In s l -> sep_ok L c s) ->
    forall x t,
      lsum (fun s => sy s x * sT s (t + 2 * L / c)) l
      = lsum (fun s => sy s x * sT s t) l.
Proof.
  intros L c l HL Hc Hok x t. apply lsum_ext. intros s Hs.
  destruct (Hok s Hs) as (H1 & H2 & H3 & H4 & H5 & H6 & H7).
  destruct (b_fixed_fixed_necessity L (slam s) (sy s) (sy1 s)
              HL H1 H2 H3 H4 H5) as [n [Hn Hlam]].
  assert (Hw : 0 < om L c n).
  { unfold om, kn. apply Rmult_lt_0_compat; [ | exact Hc].
    apply Rdiv_lt_0_compat; [ | exact HL].
    apply Rmult_lt_0_compat; [apply lt_0_INR; lia | apply PI_RGT_0]. }
  assert (H7' : forall r, derivable_pt_lim (sT1 s) r
                  (- (om L c n * om L c n) * sT s r)).
  { intro r. refine (deq _ _ _ _ (H7 r) _).
    rewrite Hlam. unfold om, kn. ring. }
  f_equal.
  rewrite (osc_unique _ _ _ Hw H6 H7' (t + 2 * L / c)).
  rewrite (osc_unique _ _ _ Hw H6 H7' t).
  replace (om L c n * (t + 2 * L / c)) with (om L c n * t + 2 * INR n * PI)
    by (unfold om, kn; field; repeat split; lra).
  rewrite cos_period, sin_period. reflexivity.
Qed.

Print Assumptions c_is_solution.
Print Assumptions c_boundary.
Print Assumptions c_coefficient_a.
Print Assumptions c_coefficient_b.
Print Assumptions c_separated_period.
