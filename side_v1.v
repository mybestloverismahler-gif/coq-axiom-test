(* side_v1.v 2026-12-30 : the same operators in other fields.
   New: pump head curve joins the class; CB mirrored for convex curves;
   Hill muscle curve is convex. The curve formulas are models. No new axiom. *)
From Coq Require Import Reals Lra.
Require Import cb_link_v1.
Require Import upper_v2.
Local Open Scope R_scope.

(* pump: head H0 - k q^2. All series / parallel / CB theorems then apply. *)
Lemma pump_scd : forall hi H0 k, 0 < k -> SCD 0 hi (fun q => H0 - k * (q * q)).
Proof.
  intros hi H0 k Hk. split.
  - intros x y t _ _ Ht. cbv beta.
    assert (0 <= k * (t * (1 - t)) * ((x - y) * (x - y))).
    { apply Rmult_le_pos; [| apply Rle_0_sqr].
      apply Rmult_le_pos; [lra |]. apply Rmult_le_pos; lra. }
    lra.
  - intros x y Hx Hxy _. cbv beta.
    assert (0 < k * ((y - x) * (y + x))).
    { apply Rmult_lt_0_compat; [exact Hk |]. apply Rmult_lt_0_compat; lra. }
    lra.
Qed.

(* convex curves: the CB bounds turn over (reuses CB on -f) *)
Section Convex.
Variables (f : R -> R) (lo hi : R).
Hypothesis cvx : conc lo hi (fun x => - f x).

Lemma neg_chord : forall a b x, a < b ->
  chord (fun y => - f y) a b x = - chord f a b x.
Proof. intros a b x H. unfold chord. cbv beta. field. apply Rgt_not_eq. lra. Qed.

Lemma cvx_inside : forall a b x, lo <= a -> a < b -> b <= hi -> a <= x <= b ->
  f x <= chord f a b x.
Proof.
  intros a b x Ha Hab Hb Hx.
  pose proof (cb_lower (fun y => - f y) lo hi cvx a b x Ha Hab Hb Hx) as K.
  cbv beta in K. rewrite neg_chord in K by exact Hab. lra.
Qed.
Lemma cvx_right : forall a b x, lo <= a -> a < b -> b <= x -> x <= hi ->
  chord f a b x <= f x.
Proof.
  intros a b x Ha Hab Hb Hx.
  pose proof (cb_right (fun y => - f y) lo hi cvx a b x Ha Hab Hb Hx) as K.
  cbv beta in K. rewrite neg_chord in K by exact Hab. lra.
Qed.
Lemma cvx_left : forall a b x, lo <= x -> x <= a -> a < b -> b <= hi ->
  chord f a b x <= f x.
Proof.
  intros a b x Hx Hxa Hab Hb.
  pose proof (cb_left (fun y => - f y) lo hi cvx a b x Hx Hxa Hab Hb) as K.
  cbv beta in K. rewrite neg_chord in K by exact Hab. lra.
Qed.
End Convex.

(* Hill's force-velocity curve F(v) = K / (v + b) - a is convex *)
Lemma hill_convex : forall hi K a b, 0 <= K -> 0 < b ->
  conc 0 hi (fun v => - (K / (v + b) - a)).
Proof.
  intros hi K a b HK Hb x y t Hx Hy Ht. cbv beta.
  assert (T1 : 0 <= t * x) by (apply Rmult_le_pos; lra).
  assert (T2 : 0 <= (1 - t) * y) by (apply Rmult_le_pos; lra).
  assert (HX : 0 < x + b) by lra.
  assert (HY : 0 < y + b) by lra.
  assert (HZ : 0 < t * (x + b) + (1 - t) * (y + b)) by lra.
  replace (t * x + (1 - t) * y + b) with (t * (x + b) + (1 - t) * (y + b)) by ring.
  assert (E : t * (K / (x + b)) + (1 - t) * (K / (y + b))
              - K / (t * (x + b) + (1 - t) * (y + b))
              = K * (t * (1 - t) * ((x - y) * (x - y)))
                * / ((x + b) * (y + b) * (t * (x + b) + (1 - t) * (y + b)))).
  { field. repeat split; apply Rgt_not_eq; lra. }
  assert (P : 0 <= K * (t * (1 - t) * ((x - y) * (x - y)))
                * / ((x + b) * (y + b) * (t * (x + b) + (1 - t) * (y + b)))).
  { apply Rmult_le_pos.
    - apply Rmult_le_pos; [exact HK |]. apply Rmult_le_pos; [| apply Rle_0_sqr].
      apply Rmult_le_pos; lra.
    - left. apply Rinv_0_lt_compat.
      apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; assumption | exact HZ]. }
  lra.
Qed.

Print Assumptions cvx_inside.
Print Assumptions hill_convex.
