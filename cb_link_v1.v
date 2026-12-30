(* cb_link_v1.v 2026-12-30 : pv_v1.v (unchanged text) + operator CB + their link.
   Contains: pv_v1.v 2026-12-29 : (1) the frozen wording of R293 (continuous case) as a Coq theorem,
   (2) its application to the single diode model with series resistance:
   current is defined for every voltage and there is exactly one maximum power point.
   The diode equation is a supplied physical model. No new axiom. *)
Require Import Reals Lra Ranalysis5.
Local Open Scope R_scope.

Lemma d_eq : forall f x l l', derivable_pt_lim f x l -> l = l' -> derivable_pt_lim f x l'.
Proof. intros f x l l' H E. rewrite <- E. exact H. Qed.
Lemma d_plus : forall f g x lf lg, derivable_pt_lim f x lf -> derivable_pt_lim g x lg ->
  derivable_pt_lim (fun y => f y + g y) x (lf + lg).
Proof. intros f g x lf lg A B. exact (derivable_pt_lim_plus f g x lf lg A B). Qed.
Lemma d_minus : forall f g x lf lg, derivable_pt_lim f x lf -> derivable_pt_lim g x lg ->
  derivable_pt_lim (fun y => f y - g y) x (lf - lg).
Proof. intros f g x lf lg A B. exact (derivable_pt_lim_minus f g x lf lg A B). Qed.
Lemma d_mult : forall f g x lf lg, derivable_pt_lim f x lf -> derivable_pt_lim g x lg ->
  derivable_pt_lim (fun y => f y * g y) x (lf * g x + f x * lg).
Proof. intros f g x lf lg A B. exact (derivable_pt_lim_mult f g x lf lg A B). Qed.
Lemma d_const : forall k x, derivable_pt_lim (fun _ => k) x 0.
Proof. intros k x. exact (derivable_pt_lim_const k x). Qed.
Lemma d_id : forall x, derivable_pt_lim (fun y => y) x 1.
Proof. intro x. exact (derivable_pt_lim_id x). Qed.
Lemma d_scal : forall k f x lf, derivable_pt_lim f x lf ->
  derivable_pt_lim (fun y => k * f y) x (k * lf).
Proof. intros k f x lf A. exact (derivable_pt_lim_scal f k x lf A). Qed.
Lemma d_cont : forall f x l, derivable_pt_lim f x l -> continuity_pt f x.
Proof. intros f x l H. apply derivable_continuous_pt. exists l. exact H. Qed.

(* ---------- R293, continuous case ---------- *)
Theorem r293 : forall (cur cur1 cur2 : R -> R) (Voc : R),
  0 < Voc ->
  (forall v, 0 <= v <= Voc -> derivable_pt_lim cur v (cur1 v)) ->
  (forall v, 0 <= v <= Voc -> derivable_pt_lim cur1 v (cur2 v)) ->
  0 < cur 0 -> cur Voc = 0 ->
  (forall v, 0 <= v <= Voc -> cur1 v < 0) ->
  (forall v, 0 <= v <= Voc -> cur2 v <= 0) ->
  exists z, 0 < z < Voc /\ cur z + z * cur1 z = 0 /\
    (forall v, 0 <= v <= Voc -> v <> z -> v * cur v < z * cur z).
Proof.
  intros cur cur1 cur2 Voc HV D1 D2 I0pos IV N1 N2.
  set (D := fun v => cur v + v * cur1 v).
  set (D' := fun v => cur1 v + (1 * cur1 v + v * cur2 v)).
  assert (DD : forall v, 0 <= v <= Voc -> derivable_pt_lim D v (D' v)).
  { intros v Hv. unfold D, D'.
    apply (d_plus cur (fun y => y * cur1 y)); [apply D1; exact Hv |].
    apply (d_mult (fun y => y) cur1); [apply d_id | apply D2; exact Hv]. }
  assert (Dneg : forall v, 0 <= v <= Voc -> D' v < 0).
  { intros v Hv. unfold D'. pose proof (N1 v Hv) as A. pose proof (N2 v Hv) as B.
    assert (v * cur2 v <= 0).
    { rewrite <- (Rmult_0_r v). apply Rmult_le_compat_l; lra. }
    lra. }
  assert (Ddec : forall x y, 0 <= x -> x < y -> y <= Voc -> D y < D x).
  { intros x y Hx Hxy Hy.
    assert (P : forall c, x <= c <= y -> derivable_pt_lim D c (D' c))
      by (intros c Hc; apply DD; lra).
    destruct (MVT_cor2 D D' x y Hxy P) as [c [E Hc]].
    assert (D' c < 0) by (apply Dneg; lra).
    assert (0 < - D' c * (y - x)) by (apply Rmult_lt_0_compat; lra).
    lra. }
  assert (D0 : D 0 = cur 0) by (unfold D; ring).
  assert (DV : D Voc < 0).
  { unfold D. rewrite IV.
    assert (0 < Voc * - cur1 Voc).
    { assert (cur1 Voc < 0) by (apply N1; lra). apply Rmult_lt_0_compat; lra. }
    lra. }
  assert (C : forall x, 0 <= x <= Voc -> continuity_pt (fun v => 0 - D v) x).
  { intros x Hx. apply (d_cont _ x (0 - D' x)).
    apply (d_minus (fun _ => 0) D); [apply d_const | apply DD; exact Hx]. }
  assert (L : 0 - D 0 < 0) by lra.
  assert (U : 0 < 0 - D Voc) by lra.
  destruct (IVT_interv (fun v => 0 - D v) 0 Voc C HV L U) as [z [Hz Ez]].
  cbv beta in Ez.
  assert (Dz : D z = 0) by lra.
  assert (Z0 : z <> 0) by (intro Q; rewrite Q in Dz; lra).
  assert (ZV : z <> Voc) by (intro Q; rewrite Q in Dz; lra).
  exists z. split; [lra |]. split; [exact Dz |].
  intros v Hv Hne.
  assert (PD : forall x, 0 <= x <= Voc -> derivable_pt_lim (fun v => v * cur v) x (D x)).
  { intros x Hx. apply d_eq with (1 * cur x + x * cur1 x).
    - apply (d_mult (fun y => y) cur); [apply d_id | apply D1; exact Hx].
    - unfold D. ring. }
  destruct (Rlt_le_dec v z) as [Lt | Ge].
  - assert (P : forall c, v <= c <= z -> derivable_pt_lim (fun v => v * cur v) c (D c))
      by (intros c Hc; apply PD; lra).
    destruct (MVT_cor2 (fun v => v * cur v) D v z Lt P) as [c [E Hc]].
    cbv beta in E.
    assert (0 < D c) by (rewrite <- Dz; apply Ddec; lra).
    assert (0 < D c * (z - v)) by (apply Rmult_lt_0_compat; lra).
    lra.
  - assert (Gt : z < v) by lra.
    assert (P : forall c, z <= c <= v -> derivable_pt_lim (fun v => v * cur v) c (D c))
      by (intros c Hc; apply PD; lra).
    destruct (MVT_cor2 (fun v => v * cur v) D z v Gt P) as [c [E Hc]].
    cbv beta in E.
    assert (D c < 0) by (rewrite <- Dz; apply Ddec; lra).
    assert (0 < - D c * (v - z)) by (apply Rmult_lt_0_compat; lra).
    lra.
Qed.

(* ---------- operator CB (new, definition only) ---------- *)
Section CB.
Variable f : R -> R.
Variables lo hi : R.
Hypothesis concave : forall x y t, lo <= x <= hi -> lo <= y <= hi -> 0 <= t <= 1 ->
  t * f x + (1 - t) * f y <= f (t * x + (1 - t) * y).

Definition chord (a b x : R) : R := f a + (f b - f a) / (b - a) * (x - a).

Lemma ratio : forall p q, 0 <= p -> p <= q -> 0 < q -> 0 <= p / q <= 1.
Proof.
  intros p q Hp Hpq Hq. split.
  - unfold Rdiv. apply Rmult_le_pos; [exact Hp | left; apply Rinv_0_lt_compat; exact Hq].
  - apply Rmult_le_reg_r with q; [exact Hq |].
    replace (p / q * q) with p by (field; apply Rgt_not_eq; lra). lra.
Qed.

Lemma cb_lower : forall a b x,
  lo <= a -> a < b -> b <= hi -> a <= x <= b -> chord a b x <= f x.
Proof.
  intros a b x Ha Hab Hb Hx.
  assert (Hne : b - a <> 0) by (apply Rgt_not_eq; lra).
  assert (Ht : 0 <= (b - x) / (b - a) <= 1) by (apply ratio; lra).
  assert (Hc := concave a b ((b - x) / (b - a)) ltac:(split; lra) ltac:(split; lra) Ht).
  replace ((b - x) / (b - a) * a + (1 - (b - x) / (b - a)) * b) with x in Hc
    by (field; exact Hne).
  replace (chord a b x)
    with ((b - x) / (b - a) * f a + (1 - (b - x) / (b - a)) * f b)
    by (unfold chord; field; exact Hne).
  exact Hc.
Qed.

Lemma cb_right : forall a b x,
  lo <= a -> a < b -> b <= x -> x <= hi -> f x <= chord a b x.
Proof.
  intros a b x Ha Hab Hbx Hx.
  assert (Hne1 : x - a <> 0) by (apply Rgt_not_eq; lra).
  assert (Hne2 : b - a <> 0) by (apply Rgt_not_eq; lra).
  assert (Ht : 0 <= (x - b) / (x - a) <= 1) by (apply ratio; lra).
  set (t := (x - b) / (x - a)) in *.
  assert (Hc := concave a x t ltac:(split; lra) ltac:(split; lra) Ht).
  replace (t * a + (1 - t) * x) with b in Hc by (unfold t; field; exact Hne1).
  apply Rmult_le_reg_l with (1 - t).
  - replace (1 - t) with ((b - a) / (x - a)) by (unfold t; field; exact Hne1).
    unfold Rdiv. apply Rmult_lt_0_compat; [lra | apply Rinv_0_lt_compat; lra].
  - replace ((1 - t) * chord a b x) with (f b - t * f a)
      by (unfold t, chord; field; repeat split; assumption).
    lra.
Qed.

Lemma cb_left : forall a b x,
  lo <= x -> x <= a -> a < b -> b <= hi -> f x <= chord a b x.
Proof.
  intros a b x Hx Hxa Hab Hb.
  assert (Hne1 : b - x <> 0) by (apply Rgt_not_eq; lra).
  assert (Hne2 : b - a <> 0) by (apply Rgt_not_eq; lra).
  assert (Ht : 0 <= (b - a) / (b - x) <= 1) by (apply ratio; lra).
  set (t := (b - a) / (b - x)) in *.
  assert (Hc := concave x b t ltac:(split; lra) ltac:(split; lra) Ht).
  replace (t * x + (1 - t) * b) with a in Hc by (unfold t; field; exact Hne1).
  apply Rmult_le_reg_l with t.
  - unfold t, Rdiv. apply Rmult_lt_0_compat; [lra | apply Rinv_0_lt_compat; lra].
  - replace (t * chord a b x) with (f a - (1 - t) * f b)
      by (unfold t, chord; field; repeat split; assumption).
    lra.
Qed.

Theorem cb_power : forall a b c d x,
  lo <= a -> a < b -> b < c -> c < d -> d <= hi -> b <= x -> x <= c -> 0 <= x ->
  x * chord b c x <= x * f x /\
  x * f x <= x * Rmin (chord a b x) (chord c d x).
Proof.
  intros a b c d x Ha Hab Hbc Hcd Hd Hbx Hxc H0. split.
  - apply Rmult_le_compat_l; [exact H0 |].
    apply cb_lower; try split; lra.
  - apply Rmult_le_compat_l; [exact H0 |].
    apply Rmin_glb.
    + apply cb_right; lra.
    + apply cb_left; lra.
Qed.
End CB.

(* ---------- single diode with series resistance ---------- *)
Section Diode.
Variables IL Is a Rs Rsh : R.
Hypotheses (HIL : 0 < IL) (HIs : 0 < Is) (Ha : 0 < a) (HRs : 0 <= Rs) (HRsh : 0 < Rsh).

(* current as a function of the junction voltage x = v + Rs i *)
Definition J (x : R) := IL - Is * (exp (/ a * x) - 1) - / Rsh * x.
Definition J1 (x : R) := 0 - (Is * / a) * exp (/ a * x) - / Rsh.
Definition J2 (x : R) := - ((Is * / a * / a) * exp (/ a * x)).
Definition h (x : R) := x - Rs * J x.
Definition hd (x : R) := 1 - Rs * J1 x.

Lemma ia : 0 < / a.  Proof. apply Rinv_0_lt_compat. exact Ha. Qed.
Lemma ir : 0 < / Rsh. Proof. apply Rinv_0_lt_compat. exact HRsh. Qed.

Lemma d_E : forall x, derivable_pt_lim (fun y => exp (/ a * y)) x (exp (/ a * x) * / a).
Proof.
  intro x.
  assert (L : derivable_pt_lim (fun y => / a * y) x (/ a)).
  { apply d_eq with (/ a * 1); [apply (d_scal (/ a) (fun y => y)); apply d_id | ring]. }
  exact (derivable_pt_lim_comp (fun y => / a * y) exp x (/ a) (exp (/ a * x)) L
           (derivable_pt_lim_exp (/ a * x))).
Qed.
Lemma d_J : forall x, derivable_pt_lim J x (J1 x).
Proof.
  intro x. apply d_eq with ((0 - Is * (exp (/ a * x) * / a - 0)) - / Rsh * 1).
  - unfold J.
    apply (d_minus (fun y => IL - Is * (exp (/ a * y) - 1)) (fun y => / Rsh * y)).
    + apply (d_minus (fun _ => IL) (fun y => Is * (exp (/ a * y) - 1))); [apply d_const |].
      apply (d_scal Is (fun y => exp (/ a * y) - 1)).
      apply (d_minus (fun y => exp (/ a * y)) (fun _ => 1)); [apply d_E | apply d_const].
    + apply (d_scal (/ Rsh) (fun y => y)). apply d_id.
  - unfold J1. ring.
Qed.
Lemma d_J1 : forall x, derivable_pt_lim J1 x (J2 x).
Proof.
  intro x. apply d_eq with (0 - (Is * / a) * (exp (/ a * x) * / a) - 0).
  - unfold J1.
    apply (d_minus (fun y => 0 - Is * / a * exp (/ a * y)) (fun _ => / Rsh));
      [| apply d_const].
    apply (d_minus (fun _ => 0) (fun y => Is * / a * exp (/ a * y))); [apply d_const |].
    apply (d_scal (Is * / a) (fun y => exp (/ a * y))). apply d_E.
  - unfold J2. ring.
Qed.
Lemma J1_neg : forall x, J1 x < 0.
Proof.
  intro x. unfold J1. pose proof ir.
  assert (0 < Is * / a * exp (/ a * x)).
  { apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [exact HIs | exact ia] | apply exp_pos]. }
  lra.
Qed.
Lemma J2_neg : forall x, J2 x < 0.
Proof.
  intro x. unfold J2.
  assert (0 < Is * / a * / a * exp (/ a * x)).
  { apply Rmult_lt_0_compat; [| apply exp_pos].
    apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [exact HIs | exact ia] | exact ia]. }
  lra.
Qed.
Lemma hd_ge : forall x, 1 <= hd x.
Proof.
  intro x. unfold hd. pose proof (J1_neg x).
  assert (0 <= Rs * - J1 x) by (apply Rmult_le_pos; lra).
  lra.
Qed.
Lemma d_h : forall x, derivable_pt_lim h x (hd x).
Proof.
  intro x. unfold h, hd.
  apply (d_minus (fun y => y) (fun y => Rs * J y)); [apply d_id |].
  apply (d_scal Rs J). apply d_J.
Qed.
Lemma h_gap : forall x y, x <= y -> y - x <= h y - h x.
Proof.
  intros x y [Lt | Eq].
  - assert (P : forall c, x <= c <= y -> derivable_pt_lim h c (hd c)) by (intros c _; apply d_h).
    destruct (MVT_cor2 h hd x y Lt P) as [c [E _]].
    rewrite E. rewrite <- (Rmult_1_l (y - x)) at 1.
    apply Rmult_le_compat_r; [lra | apply hd_ge].
  - rewrite Eq. lra.
Qed.
Lemma J_dec : forall x y, x < y -> J y < J x.
Proof.
  intros x y Lt.
  assert (P : forall c, x <= c <= y -> derivable_pt_lim J c (J1 c)) by (intros c _; apply d_J).
  destruct (MVT_cor2 J J1 x y Lt P) as [c [E _]].
  assert (0 < - J1 c * (y - x)).
  { apply Rmult_lt_0_compat; [pose proof (J1_neg c); lra | lra]. }
  lra.
Qed.

(* the inverse of h exists (no choice axiom: the intermediate value theorem) *)
Lemma h_inv : forall v, { x : R | h x = v }.
Proof.
  intro v.
  set (lo := Rmin 0 (v - h 0) - 1). set (hi := Rmax 0 (v - h 0) + 1).
  pose proof (Rmin_l 0 (v - h 0)) as m1. pose proof (Rmin_r 0 (v - h 0)) as m2.
  pose proof (Rmax_l 0 (v - h 0)) as M1. pose proof (Rmax_r 0 (v - h 0)) as M2.
  assert (C : forall x, lo <= x <= hi -> continuity_pt (fun y => h y - v) x).
  { intros x _. apply (d_cont _ x (hd x - 0)).
    apply (d_minus h (fun _ => v)); [apply d_h | apply d_const]. }
  assert (LH : lo < hi) by (unfold lo, hi; lra).
  assert (N : h lo - v < 0).
  { assert (lo <= 0) as Q by (unfold lo; lra).
    pose proof (h_gap lo 0 Q). unfold lo in *. lra. }
  assert (P : 0 < h hi - v).
  { assert (0 <= hi) as Q by (unfold hi; lra).
    pose proof (h_gap 0 hi Q). unfold hi in *. lra. }
  destruct (IVT_interv (fun y => h y - v) lo hi C LH N P) as [z [_ E]].
  cbv beta in E. exists z. lra.
Qed.
Definition g (v : R) := proj1_sig (h_inv v).
Lemma g_eq : forall v, h (g v) = v.
Proof. intro v. exact (proj2_sig (h_inv v)). Qed.
Lemma g_h : forall x, g (h x) = x.
Proof.
  intro x. pose proof (g_eq (h x)) as E.
  destruct (Rle_dec (g (h x)) x) as [L | L].
  - pose proof (h_gap _ _ L). lra.
  - assert (x <= g (h x)) as Q by lra. pose proof (h_gap _ _ Q). lra.
Qed.
Lemma g_lip : forall v w, v <= w -> 0 <= g w - g v <= w - v.
Proof.
  intros v w Hvw. pose proof (g_eq v) as Ev. pose proof (g_eq w) as Ew.
  assert (M : g v <= g w).
  { destruct (Rle_dec (g v) (g w)) as [L | L]; [exact L |].
    assert (g w <= g v) as Q by lra. pose proof (h_gap _ _ Q). lra. }
  pose proof (h_gap _ _ M). lra.
Qed.
Lemma d_g : forall v, derivable_pt_lim g v (/ hd (g v)).
Proof.
  intros v eps He.
  destruct (d_h (g v) eps He) as [delta Hd]. exists delta. intros e Hne Hlt.
  set (k := g (v + e) - g v).
  assert (Hk : k <> 0).
  { intro Q. unfold k in Q. apply Hne.
    assert (g (v + e) = g v) as Q1 by lra.
    pose proof (g_eq (v + e)) as A. rewrite Q1, g_eq in A. lra. }
  assert (Hle : Rabs k <= Rabs e).
  { unfold k. destruct (Rle_dec 0 e) as [P | P].
    - assert (v <= v + e) as Q by lra. pose proof (g_lip _ _ Q) as [B1 B2].
      rewrite (Rabs_pos_eq _ B1), (Rabs_pos_eq e P). lra.
    - assert (v + e <= v) as Q by lra. pose proof (g_lip _ _ Q) as [B1 B2].
      rewrite (Rabs_left1 (g (v + e) - g v)) by lra. rewrite (Rabs_left1 e) by lra. lra. }
  specialize (Hd k Hk (Rle_lt_trans _ _ _ Hle Hlt)).
  assert (E : h (g v + k) - h (g v) = e).
  { replace (g v + k) with (g (v + e)) by (unfold k; ring). rewrite !g_eq. ring. }
  rewrite E in Hd.
  pose proof (hd_ge (g v)) as G. set (d := hd (g v)) in *.
  assert (Hdn : d <> 0) by (apply Rgt_not_eq; lra).
  replace (k / e - / d) with (- ((e / k - d) * (k / e) * / d))
    by (field; repeat split; assumption).
  rewrite Rabs_Ropp, !Rabs_mult.
  assert (B : Rabs (k / e) <= 1).
  { apply Rmult_le_reg_r with (Rabs e); [apply Rabs_pos_lt; exact Hne |].
    rewrite <- Rabs_mult. replace (k / e * e) with k by (field; exact Hne).
    rewrite Rmult_1_l. exact Hle. }
  assert (C : Rabs (/ d) <= 1).
  { rewrite Rabs_pos_eq by (left; apply Rinv_0_lt_compat; lra).
    apply Rmult_le_reg_r with d; [lra |]. rewrite Rinv_l by exact Hdn. lra. }
  apply Rle_lt_trans with (Rabs (e / k - d) * 1 * 1).
  - apply Rmult_le_compat;
      [apply Rmult_le_pos; apply Rabs_pos | apply Rabs_pos | | exact C].
    apply Rmult_le_compat_l; [apply Rabs_pos | exact B].
  - rewrite !Rmult_1_r. exact Hd.
Qed.

(* terminal current and its two derivatives *)
Definition cur (v : R) := J (g v).
Definition cur1 (v : R) := J1 (g v) * / hd (g v).
Definition cur2 (v : R) := J2 (g v) / (hd (g v) * hd (g v)) * / hd (g v).

Lemma d_F : forall x, derivable_pt_lim (fun y => J1 y / hd y) x (J2 x / (hd x * hd x)).
Proof.
  intro x.
  assert (Dhd : derivable_pt_lim hd x (0 - Rs * J2 x)).
  { unfold hd. apply (d_minus (fun _ => 1) (fun y => Rs * J1 y)); [apply d_const |].
    apply (d_scal Rs J1). apply d_J1. }
  pose proof (hd_ge x) as G.
  assert (N : hd x <> 0) by (apply Rgt_not_eq; lra).
  apply d_eq with ((J2 x * hd x - (0 - Rs * J2 x) * J1 x) / Rsqr (hd x)).
  - exact (derivable_pt_lim_div J1 hd x _ _ (d_J1 x) Dhd N).
  - unfold Rsqr. unfold hd in *. field; apply Rgt_not_eq; lra.
Qed.
Lemma d_cur : forall v, derivable_pt_lim cur v (cur1 v).
Proof.
  intro v. unfold cur1.
  exact (derivable_pt_lim_comp g J v _ _ (d_g v) (d_J (g v))).
Qed.
Lemma d_cur1 : forall v, derivable_pt_lim cur1 v (cur2 v).
Proof.
  intro v. unfold cur2.
  exact (derivable_pt_lim_comp g (fun y => J1 y / hd y) v _ _ (d_g v) (d_F (g v))).
Qed.
Lemma cur1_neg : forall v, cur1 v < 0.
Proof.
  intro v. unfold cur1. pose proof (hd_ge (g v)). pose proof (J1_neg (g v)).
  assert (0 < - J1 (g v) * / hd (g v)).
  { apply Rmult_lt_0_compat; [lra | apply Rinv_0_lt_compat; lra]. }
  lra.
Qed.
Lemma cur2_neg : forall v, cur2 v <= 0.
Proof.
  intro v. unfold cur2, Rdiv. pose proof (hd_ge (g v)). pose proof (J2_neg (g v)).
  assert (0 < / hd (g v)) by (apply Rinv_0_lt_compat; lra).
  assert (0 < / (hd (g v) * hd (g v))).
  { apply Rinv_0_lt_compat. apply Rmult_lt_0_compat; lra. }
  assert (0 < - J2 (g v) * / (hd (g v) * hd (g v)) * / hd (g v)).
  { apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; lra | assumption]. }
  lra.
Qed.

Lemma model_eq : forall v, J (v + Rs * cur v) = cur v.
Proof.
  intro v. unfold cur. pose proof (g_eq v) as E. unfold h in E.
  replace (v + Rs * J (g v)) with (g v) by lra. reflexivity.
Qed.
Lemma model_unique : forall v i, J (v + Rs * i) = i -> i = cur v.
Proof.
  intros v i E.
  assert (H : h (v + Rs * i) = v) by (unfold h; rewrite E; ring).
  unfold cur. rewrite <- H at 1. rewrite g_h. symmetry. exact E.
Qed.
Lemma open_circuit : exists Voc, 0 < Voc /\ cur Voc = 0.
Proof.
  assert (A0 : J 0 = IL) by (unfold J; rewrite !Rmult_0_r, exp_0; ring).
  set (top := IL * Rsh).
  assert (Ht : 0 < top) by (unfold top; apply Rmult_lt_0_compat; assumption).
  assert (At : J top < 0).
  { unfold J. replace (/ Rsh * top) with IL
      by (unfold top; field; apply Rgt_not_eq; exact HRsh).
    assert (1 < exp (/ a * top)).
    { rewrite <- exp_0. apply exp_increasing. apply Rmult_lt_0_compat; [exact ia | exact Ht]. }
    assert (0 < Is * (exp (/ a * top) - 1)) by (apply Rmult_lt_0_compat; lra).
    lra. }
  assert (C : forall x, 0 <= x <= top -> continuity_pt (fun y => 0 - J y) x).
  { intros x _. apply (d_cont _ x (0 - J1 x)).
    apply (d_minus (fun _ => 0) J); [apply d_const | apply d_J]. }
  assert (L : 0 - J 0 < 0) by lra.
  assert (U : 0 < 0 - J top) by lra.
  destruct (IVT_interv (fun y => 0 - J y) 0 top C Ht L U) as [x [Hx Ex]].
  assert (Jx : J x = 0) by lra.
  assert (Xn : x <> 0) by (intro Q; rewrite Q in Jx; lra).
  exists x. split; [lra |].
  assert (H : h x = x) by (unfold h; rewrite Jx; ring).
  unfold cur. rewrite <- H at 1. rewrite g_h. exact Jx.
Qed.
Lemma short_circuit : 0 < cur 0.
Proof.
  assert (A0 : J 0 = IL) by (unfold J; rewrite !Rmult_0_r, exp_0; ring).
  unfold cur. pose proof (g_eq 0) as E. unfold h in E.
  destruct (Rlt_le_dec 0 (J (g 0))) as [P | N]; [exact P |]. exfalso.
  assert (Q : g 0 <= 0).
  { assert (0 <= Rs * - J (g 0)) by (apply Rmult_le_pos; lra). lra. }
  destruct Q as [Q | Q].
  - pose proof (J_dec _ _ Q). lra.
  - rewrite Q in N. lra.
Qed.

Theorem diode_mpp : exists Voc Vm, 0 < Vm < Voc /\ cur Voc = 0 /\
  (forall v, J (v + Rs * cur v) = cur v) /\
  (forall v i, J (v + Rs * i) = i -> i = cur v) /\
  (forall v, 0 <= v <= Voc -> v <> Vm -> v * cur v < Vm * cur Vm).
Proof.
  destruct open_circuit as [Voc [HV EV]].
  assert (P1 : forall v, 0 <= v <= Voc -> derivable_pt_lim cur v (cur1 v))
    by (intros v _; apply d_cur).
  assert (P2 : forall v, 0 <= v <= Voc -> derivable_pt_lim cur1 v (cur2 v))
    by (intros v _; apply d_cur1).
  assert (P3 : forall v, 0 <= v <= Voc -> cur1 v < 0) by (intros v _; apply cur1_neg).
  assert (P4 : forall v, 0 <= v <= Voc -> cur2 v <= 0) by (intros v _; apply cur2_neg).
  destruct (r293 cur cur1 cur2 Voc HV P1 P2 short_circuit EV P3 P4) as [Vm [Hm [_ Max]]].
  exists Voc, Vm. split; [exact Hm |]. split; [exact EV |].
  split; [apply model_eq |]. split; [apply model_unique | exact Max].
Qed.
(* ---------- new link: the diode curve satisfies the CB assumption ---------- *)
Lemma cur1_anti : forall x y, x < y -> cur1 y <= cur1 x.
Proof.
  intros x y Lt.
  assert (P : forall c, x <= c <= y -> derivable_pt_lim cur1 c (cur2 c))
    by (intros c _; apply d_cur1).
  destruct (MVT_cor2 cur1 cur2 x y Lt P) as [c [E _]].
  assert (0 <= - cur2 c * (y - x)).
  { apply Rmult_le_pos; [pose proof (cur2_neg c); lra | lra]. }
  lra.
Qed.

Lemma cur_concave_lt : forall x y t, x < y -> 0 < t < 1 ->
  t * cur x + (1 - t) * cur y <= cur (t * x + (1 - t) * y).
Proof.
  intros x y t Lt Ht.
  set (z := t * x + (1 - t) * y).
  assert (Z1 : x < z).
  { assert (0 < (1 - t) * (y - x)) by (apply Rmult_lt_0_compat; lra). unfold z. lra. }
  assert (Z2 : z < y).
  { assert (0 < t * (y - x)) by (apply Rmult_lt_0_compat; lra). unfold z. lra. }
  assert (P1 : forall c, x <= c <= z -> derivable_pt_lim cur c (cur1 c))
    by (intros c _; apply d_cur).
  assert (P2 : forall c, z <= c <= y -> derivable_pt_lim cur c (cur1 c))
    by (intros c _; apply d_cur).
  destruct (MVT_cor2 cur cur1 x z Z1 P1) as [c1 [E1 H1]].
  destruct (MVT_cor2 cur cur1 z y Z2 P2) as [c2 [E2 H2]].
  assert (A : cur1 c2 <= cur1 c1) by (apply cur1_anti; lra).
  assert (K : 0 <= t * (1 - t) * (y - x) * (cur1 c1 - cur1 c2)).
  { repeat apply Rmult_le_pos; lra. }
  assert (G : t * cur x + (1 - t) * cur y - cur z
              = - (t * (1 - t) * (y - x) * (cur1 c1 - cur1 c2))).
  { replace (cur x) with (cur z - cur1 c1 * (z - x)) by lra.
    replace (cur y) with (cur z + cur1 c2 * (y - z)) by lra.
    unfold z. ring. }
  lra.
Qed.

Lemma cur_concave : forall Voc x y t, 0 <= x <= Voc -> 0 <= y <= Voc -> 0 <= t <= 1 ->
  t * cur x + (1 - t) * cur y <= cur (t * x + (1 - t) * y).
Proof.
  intros Voc x y t _ _ [T0 T1].
  destruct T0 as [T0 | T0]; [| subst t; replace (0 * x + (1 - 0) * y) with y by ring; lra].
  destruct T1 as [T1 | T1]; [| subst t; replace (1 * x + (1 - 1) * y) with x by ring; lra].
  destruct (Rtotal_order x y) as [L | [L | L]].
  - apply cur_concave_lt; [exact L | split; assumption].
  - subst y. replace (t * x + (1 - t) * x) with x by ring. lra.
  - replace (t * x + (1 - t) * y) with ((1 - t) * y + (1 - (1 - t)) * x) by ring.
    replace (t * cur x + (1 - t) * cur y)
      with ((1 - t) * cur y + (1 - (1 - t)) * cur x) by ring.
    apply cur_concave_lt; [exact L | split; lra].
Qed.

(* sample points -> bounds that contain the maximum power of the diode model *)
Theorem diode_cb : exists Voc Vm, 0 < Vm < Voc /\ cur Voc = 0 /\
  (forall p q x, 0 <= p -> p < q -> q <= Voc -> p <= x <= q ->
     x * chord cur p q x <= Vm * cur Vm) /\
  (forall p q, 0 <= p -> p < q -> q <= Vm -> Vm * cur Vm <= Vm * chord cur p q Vm) /\
  (forall p q, Vm <= p -> p < q -> q <= Voc -> Vm * cur Vm <= Vm * chord cur p q Vm).
Proof.
  destruct diode_mpp as [Voc [Vm [Hm [EV [_ [_ Max]]]]]].
  exists Voc, Vm. split; [exact Hm |]. split; [exact EV |]. split; [| split].
  - intros p q x Hp Hpq Hq Hx.
    apply Rle_trans with (x * cur x).
    + apply Rmult_le_compat_l; [lra |].
      apply (cb_lower cur 0 Voc (cur_concave Voc)); [lra | lra | lra | exact Hx].
    + destruct (Req_dec x Vm) as [E | N]; [rewrite E; lra |].
      left. apply Max; [lra | exact N].
  - intros p q Hp Hpq Hq. apply Rmult_le_compat_l; [lra |].
    apply (cb_right cur 0 Voc (cur_concave Voc)); lra.
  - intros p q Hp Hpq Hq. apply Rmult_le_compat_l; [lra |].
    apply (cb_left cur 0 Voc (cur_concave Voc)); lra.
Qed.
End Diode.

Print Assumptions cb_power.
Print Assumptions diode_cb.
