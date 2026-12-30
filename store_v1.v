(* store_v1.v 2026-12-30 : receiving side on upper_v2 (referenced, not copied).
   samples -> power interval -> converter -> battery charging current -> charge.
   Assumptions (models, not proved): the converter holds the source at its
   maximum power, its efficiency is given, the battery reads V = E + r i.
   No new axiom. *)
From Coq Require Import Reals Lra List.
Require Import cb_link_v1.
Require Import upper_v2.
Import ListNotations.
Local Open Scope R_scope.

(* charging current of a battery (EMF E, internal resistance r) fed power P *)
Definition chg (E r P : R) := (sqrt (E * E + 4 * r * P) - E) / (2 * r).

Lemma chg_spec : forall E r P, 0 < E -> 0 < r -> 0 <= P ->
  0 <= chg E r P /\ (E + r * chg E r P) * chg E r P = P.
Proof.
  intros E r P HE Hr HP.
  assert (A : 0 <= r * P) by (apply Rmult_le_pos; lra).
  assert (B : 0 <= E * E) by (apply Rmult_le_pos; lra).
  assert (S2 : sqrt (E * E + 4 * r * P) * sqrt (E * E + 4 * r * P)
               = E * E + 4 * r * P) by (apply sqrt_sqrt; lra).
  assert (SE : E <= sqrt (E * E + 4 * r * P)).
  { apply Rle_trans with (sqrt (E * E)).
    - rewrite sqrt_square; lra.
    - apply sqrt_le_1_alt. lra. }
  unfold chg. set (s := sqrt (E * E + 4 * r * P)) in *. split.
  - unfold Rdiv. apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra].
  - replace ((E + r * ((s - E) / (2 * r))) * ((s - E) / (2 * r)))
      with ((s * s - E * E) / (4 * r)) by (field; repeat split; apply Rgt_not_eq; lra).
    rewrite S2. field; repeat split; apply Rgt_not_eq; lra.
Qed.

(* the physical current is the only non-negative one, and grows with power *)
Lemma chg_order : forall E r i j, 0 < E -> 0 < r -> 0 <= i -> 0 <= j ->
  (E + r * i) * i <= (E + r * j) * j -> i <= j.
Proof.
  intros E r i j HE Hr Hi Hj H. destruct (Rle_dec i j) as [L | L]; [exact L |].
  assert (A : 0 <= r * (i + j)) by (apply Rmult_le_pos; lra).
  assert (B : 0 < (i - j) * (E + r * (i + j))) by (apply Rmult_lt_0_compat; lra).
  lra.
Qed.

Lemma chg_mono : forall E r P Q, 0 < E -> 0 < r -> 0 <= P -> P <= Q ->
  chg E r P <= chg E r Q.
Proof.
  intros E r P Q HE Hr HP HPQ.
  assert (HQ : 0 <= Q) by lra.
  destruct (chg_spec E r P HE Hr HP) as [N1 E1].
  destruct (chg_spec E r Q HE Hr HQ) as [N2 E2].
  apply (chg_order E r); [exact HE | exact Hr | exact N1 | exact N2 |].
  rewrite E1, E2. exact HPQ.
Qed.

(* connection to the network layer: samples -> interval of charging current *)
Theorem samples_to_current : forall E r e vlo vhi f Vm a b x p q,
  0 < E -> 0 < r -> 0 <= e -> SCD vlo vhi f ->
  vlo <= Vm -> Vm <= vhi -> 0 <= Vm ->
  (forall v, vlo <= v <= vhi -> v * f v <= Vm * f Vm) ->
  vlo <= a -> a < b -> b <= vhi -> a <= x -> x <= b -> 0 <= x ->
  0 <= x * chord f a b x ->
  (vlo <= p /\ p < q /\ q <= Vm) \/ (Vm <= p /\ p < q /\ q <= vhi) ->
  chg E r (e * (x * chord f a b x)) <= chg E r (e * (Vm * f Vm)) /\
  chg E r (e * (Vm * f Vm)) <= chg E r (e * (Vm * chord f p q Vm)).
Proof.
  intros E r e vlo vhi f Vm a b x p q HE Hr He Sc V1 V2 V0 Max
         Ha Hab Hb Hax Hxb Hx0 HL Hpq.
  destruct Sc as [C _].
  assert (L1 : x * chord f a b x <= x * f x).
  { apply Rmult_le_compat_l; [exact Hx0 |].
    apply (cb_lower f vlo vhi C); [exact Ha | exact Hab | exact Hb | split; assumption]. }
  assert (L2 : x * f x <= Vm * f Vm) by (apply Max; split; lra).
  assert (U : Vm * f Vm <= Vm * chord f p q Vm).
  { apply Rmult_le_compat_l; [exact V0 |].
    destruct Hpq as [[P1 [P2 P3]] | [P1 [P2 P3]]].
    - apply (cb_right f vlo vhi C); assumption.
    - apply (cb_left f vlo vhi C); assumption. }
  split; apply chg_mono; try assumption.
  - apply Rmult_le_pos; assumption.
  - apply Rmult_le_compat_l; [exact He | lra].
  - apply Rmult_le_pos; lra.
  - apply Rmult_le_compat_l; [exact He | exact U].
Qed.

(* accumulation over time: each step has a measured interval [low, high] *)
Record step := { dt : R; eff : R; pw : R; low : R; high : R }.

Fixpoint charge (E r : R) (k : step -> R) (l : list step) : R :=
  match l with
  | [] => 0
  | s :: t => dt s * chg E r (k s) + charge E r k t
  end.

Theorem charge_bounds : forall E r e1 e2 l, 0 < E -> 0 < r -> 0 <= e1 ->
  Forall (fun s => 0 <= dt s /\ e1 <= eff s /\ eff s <= e2 /\
                   0 <= low s /\ low s <= pw s /\ pw s <= high s) l ->
  charge E r (fun s => e1 * low s) l <= charge E r (fun s => eff s * pw s) l /\
  charge E r (fun s => eff s * pw s) l <= charge E r (fun s => e2 * high s) l.
Proof.
  intros E r e1 e2 l HE Hr H1 H. induction H as [| s t Hs Ht IH]; simpl.
  - lra.
  - destruct Hs as [Hd [Ha [Hb [Hc [Hp Hq]]]]].
    assert (A : chg E r (e1 * low s) <= chg E r (eff s * pw s)).
    { apply chg_mono; [exact HE | exact Hr | apply Rmult_le_pos; lra |].
      apply Rmult_le_compat; lra. }
    assert (B : chg E r (eff s * pw s) <= chg E r (e2 * high s)).
    { apply chg_mono; [exact HE | exact Hr | apply Rmult_le_pos; lra |].
      apply Rmult_le_compat; lra. }
    assert (A' : dt s * chg E r (e1 * low s) <= dt s * chg E r (eff s * pw s))
      by (apply Rmult_le_compat_l; assumption).
    assert (B' : dt s * chg E r (eff s * pw s) <= dt s * chg E r (e2 * high s))
      by (apply Rmult_le_compat_l; assumption).
    destruct IH. split; lra.
Qed.

Print Assumptions samples_to_current.
Print Assumptions charge_bounds.
