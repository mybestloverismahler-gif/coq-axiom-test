(* upper_v2.v 2026-12-30 (v1 + Unshelve in diode_scd; statements unchanged) : upper layer on cb_link_v1 (referenced, not copied).
   The CB assumption survives series and parallel connection; mismatch bounds.
   Ideal connections (KCL, KVL) are modelling assumptions. No new axiom. *)
From Coq Require Import Reals Lra List.
Require Import cb_link_v1.
Import ListNotations.
Local Open Scope R_scope.

(* class: concave and strictly decreasing on [lo,hi] *)
Definition conc (lo hi : R) (f : R -> R) := forall x y t,
  lo <= x <= hi -> lo <= y <= hi -> 0 <= t <= 1 ->
  t * f x + (1 - t) * f y <= f (t * x + (1 - t) * y).
Definition sdec (lo hi : R) (f : R -> R) := forall x y,
  lo <= x -> x < y -> y <= hi -> f y < f x.
Definition SCD (lo hi : R) (f : R -> R) := conc lo hi f /\ sdec lo hi f.

(* 1. adding two curves (parallel: currents; series: voltages) *)
Lemma scd_add : forall lo hi f g, SCD lo hi f -> SCD lo hi g ->
  SCD lo hi (fun x => f x + g x).
Proof.
  intros lo hi f g [C1 D1] [C2 D2]. split.
  - intros x y t Hx Hy Ht. cbv beta.
    pose proof (C1 x y t Hx Hy Ht). pose proof (C2 x y t Hx Hy Ht). lra.
  - intros x y Hx Hxy Hy. cbv beta.
    pose proof (D1 x y Hx Hxy Hy). pose proof (D2 x y Hx Hxy Hy). lra.
Qed.

Fixpoint psum (f : R -> R) (l : list (R -> R)) (x : R) : R :=
  match l with [] => f x | g :: r => f x + psum g r x end.

Theorem many_closed : forall lo hi l f, SCD lo hi f -> Forall (SCD lo hi) l ->
  SCD lo hi (psum f l).
Proof.
  intros lo hi l. induction l as [| g r IH]; intros f Hf Hl.
  - exact Hf.
  - inversion Hl as [| ? ? Hg Hr]; subst.
    change (SCD lo hi (fun x => f x + psum g r x)).
    apply scd_add; [exact Hf | apply IH; assumption].
Qed.

(* 2. reading a curve the other way round (I of V <-> V of I) *)
Theorem invert_closed : forall lo hi f ilo ihi u, SCD lo hi f ->
  (forall i, ilo <= i <= ihi -> lo <= u i <= hi /\ f (u i) = i) ->
  SCD ilo ihi u.
Proof.
  intros lo hi f ilo ihi u [C D] U.
  assert (M : forall x y, lo <= x <= hi -> lo <= y <= hi -> f y <= f x -> x <= y).
  { intros x y Hx Hy Hf. destruct (Rle_dec x y) as [L | L]; [exact L |].
    assert (f x < f y) by (apply D; lra). lra. }
  split.
  - intros i j t Hi Hj Ht.
    destruct (U i Hi) as [Ri Ei]. destruct (U j Hj) as [Rj Ej].
    assert (Hk : ilo <= t * i + (1 - t) * j <= ihi).
    { destruct Hi, Hj, Ht. split.
      - assert (0 <= t * (i - ilo)) by (apply Rmult_le_pos; lra).
        assert (0 <= (1 - t) * (j - ilo)) by (apply Rmult_le_pos; lra). lra.
      - assert (0 <= t * (ihi - i)) by (apply Rmult_le_pos; lra).
        assert (0 <= (1 - t) * (ihi - j)) by (apply Rmult_le_pos; lra). lra. }
    destruct (U _ Hk) as [Rk Ek].
    assert (Hz : lo <= t * u i + (1 - t) * u j <= hi).
    { destruct Ri, Rj, Ht. split.
      - assert (0 <= t * (u i - lo)) by (apply Rmult_le_pos; lra).
        assert (0 <= (1 - t) * (u j - lo)) by (apply Rmult_le_pos; lra). lra.
      - assert (0 <= t * (hi - u i)) by (apply Rmult_le_pos; lra).
        assert (0 <= (1 - t) * (hi - u j)) by (apply Rmult_le_pos; lra). lra. }
    apply M; [exact Hz | exact Rk |]. rewrite Ek.
    pose proof (C (u i) (u j) t Ri Rj Ht) as K. rewrite Ei, Ej in K. exact K.
  - intros i j Hi Hij Hj.
    destruct (U i ltac:(split; lra)) as [Ri Ei].
    destruct (U j ltac:(split; lra)) as [Rj Ej].
    destruct (Rlt_le_dec (u j) (u i)) as [L | L]; [exact L |]. exfalso.
    destruct L as [L | L].
    + assert (f (u j) < f (u i)) by (apply D; lra). lra.
    + rewrite L in Ei. lra.
Qed.

(* 3. wiring resistance as a series element *)
Lemma resistor_scd : forall lo hi r, 0 < r -> SCD lo hi (fun i => - r * i).
Proof.
  intros lo hi r Hr. split.
  - intros x y t _ _ _. cbv beta. lra.
  - intros x y _ Hxy _. cbv beta.
    assert (0 < r * (y - x)) by (apply Rmult_lt_0_compat; lra). lra.
Qed.

(* a source with internal resistance (battery, supply) is in the same class,
   so it connects to the same series and parallel rules *)
Lemma source_scd : forall lo hi E r, 0 < r -> SCD lo hi (fun i => E - r * i).
Proof.
  intros lo hi E r Hr. split.
  - intros x y t _ _ _. cbv beta. lra.
  - intros x y _ Hxy _. cbv beta.
    assert (0 < r * (y - x)) by (apply Rmult_lt_0_compat; lra). lra.
Qed.

(* 4. the checked diode model belongs to the class *)
Theorem diode_scd : forall IL Is a Rs Rsh hi,
  0 < IL -> 0 < Is -> 0 < a -> 0 <= Rs -> 0 < Rsh ->
  exists f, (forall v, J IL Is a Rsh (v + Rs * f v) = f v) /\ SCD 0 hi f.
Proof.
  intros IL Is a Rs Rsh hi H1 H2 H3 H4 H5. eexists.
  match goal with |- ?P /\ _ => assert (E : P) end.
  { intro v. eapply model_eq; eassumption. }
  split; [exact E | split].
  - intros x y t Hx Hy Ht. eapply cur_concave; eassumption.
  - intros x y Hx Hxy Hy.
    match goal with |- ?F y < ?F x => set (u := F) in * end.
    destruct (Rlt_le_dec (u y) (u x)) as [L | L]; [exact L |]. exfalso.
    pose proof (E x) as Ex. pose proof (E y) as Ey.
    assert (M : x + Rs * u x < y + Rs * u y).
    { assert (0 <= Rs * (u y - u x)) by (apply Rmult_le_pos; lra). lra. }
    assert (N : J IL Is a Rsh (y + Rs * u y) < J IL Is a Rsh (x + Rs * u x))
      by (eapply J_dec; first [eassumption | lra]).
    lra.
  Unshelve. all: assumption.
Qed.

(* 5. network: several strings in parallel, the first one built from series
   elements plus wiring resistance; CB bounds apply to the whole network *)
Theorem network_cb : forall ilo ihi vlo vhi u1 us r w ws,
  SCD ilo ihi u1 -> Forall (SCD ilo ihi) us -> 0 < r ->
  (forall v, vlo <= v <= vhi ->
     ilo <= w v <= ihi /\ psum u1 us (w v) + - r * w v = v) ->
  Forall (SCD vlo vhi) ws ->
  SCD vlo vhi (psum w ws) /\
  (forall a b x, vlo <= a -> a < b -> b <= vhi -> a <= x <= b -> 0 <= x ->
     x * chord (psum w ws) a b x <= x * psum w ws x) /\
  (forall a b x, vlo <= a -> a < b -> b <= x -> x <= vhi -> 0 <= x ->
     x * psum w ws x <= x * chord (psum w ws) a b x) /\
  (forall a b x, vlo <= x -> x <= a -> a < b -> b <= vhi -> 0 <= x ->
     x * psum w ws x <= x * chord (psum w ws) a b x).
Proof.
  intros ilo ihi vlo vhi u1 us r w ws H1 Hs Hr Hw Hws.
  assert (Sv : SCD ilo ihi (fun i => psum u1 us i + - r * i)).
  { apply (scd_add ilo ihi (psum u1 us) (fun i => - r * i));
      [apply many_closed; assumption | apply resistor_scd; exact Hr]. }
  assert (W : SCD vlo vhi w).
  { exact (invert_closed ilo ihi _ vlo vhi w Sv Hw). }
  assert (N : SCD vlo vhi (psum w ws)) by (apply many_closed; assumption).
  split; [exact N |]. destruct N as [C _].
  split; [| split]; intros a b x.
  - intros Ha Hab Hb Hx H0. apply Rmult_le_compat_l; [exact H0 |].
    apply (cb_lower (psum w ws) vlo vhi C); assumption.
  - intros Ha Hab Hbx Hx H0. apply Rmult_le_compat_l; [exact H0 |].
    apply (cb_right (psum w ws) vlo vhi C); assumption.
  - intros Hx Hxa Hab Hb H0. apply Rmult_le_compat_l; [exact H0 |].
    apply (cb_left (psum w ws) vlo vhi C); assumption.
Qed.

(* 6. mismatch: guaranteed power of unequal elements sharing one port.
   An element is (curve, its own maximum power point). *)
Fixpoint total (l : list ((R -> R) * R)) (x : R) : R :=
  match l with [] => 0 | e :: r => fst e x + total r x end.
Fixpoint best (l : list ((R -> R) * R)) : R :=
  match l with [] => 0 | e :: r => snd e * fst e (snd e) + best r end.

Theorem mismatch_lower : forall hi m M l, 0 <= m ->
  Forall (fun e => sdec 0 hi (fst e) /\ m <= snd e <= M /\ snd e <= hi /\
                   0 <= fst e (snd e)) l ->
  m * best l <= M * (m * total l m).
Proof.
  intros hi m M l Hm H. induction H as [| e r He Hr IH]; simpl.
  - lra.
  - destruct He as [D [[H1 H2] [H3 H4]]].
    assert (K : fst e (snd e) <= fst e m).
    { destruct H1 as [H1 | H1]; [left; apply D; lra | rewrite H1; lra]. }
    assert (A : snd e * fst e (snd e) <= M * fst e m).
    { apply Rle_trans with (M * fst e (snd e));
        [apply Rmult_le_compat_r; lra | apply Rmult_le_compat_l; lra]. }
    assert (B : m * (snd e * fst e (snd e)) <= m * (M * fst e m))
      by (apply Rmult_le_compat_l; lra).
    lra.
Qed.

Theorem mismatch_upper : forall hi l,
  Forall (fun e => forall v, 0 <= v <= hi ->
                   v * fst e v <= snd e * fst e (snd e)) l ->
  forall v, 0 <= v <= hi -> v * total l v <= best l.
Proof.
  intros hi l H v Hv. induction H as [| e r He Hr IH]; simpl.
  - lra.
  - pose proof (He v Hv). lra.
Qed.

(* the two readings of a parallel connection are the same sum *)
Lemma total_psum : forall r f x, psum f (map fst r) x = f x + total r x.
Proof.
  induction r as [| e r IH]; intros f x; simpl.
  - lra.
  - rewrite IH. lra.
Qed.

Print Assumptions network_cb.
Print Assumptions diode_scd.
Print Assumptions mismatch_lower.
