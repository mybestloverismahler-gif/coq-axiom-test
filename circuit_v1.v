(* circuit_v1.v 2026-12-29 : series + shunt resistors as two-port stages,
   and interval bounds.  Builds on twoport_v1.  Math only: the element
   matrices are modelling assumptions (Ohm, KVL, KCL), not proved here. *)
Require Import Reals Lra.
Require twoport_v1.
Local Open Scope R_scope.

Definition Es (r : R) := twoport_v1.M R 1 r 0 1.
Definition Ep (r : R) := twoport_v1.M R 1 0 (/ r) 1.
Definition par2 (x y : R) := / (/ x + / y).
Definition par3 (x y z : R) := / (/ x + / y + / z).
Definition vout (E r1 r2 r3 : R) := E * / (1 + r1 * (/ r2 + / r3)).
Definition share (x y : R) := / (1 + y * / x).

(* 1. input state of series stage followed by shunt stage, loaded by r3 *)
Theorem divider_state : forall r1 r2 r3 vo,
  twoport_v1.mv R Rplus Rmult
    (twoport_v1.mm R Rplus Rmult (Es r1) (Ep r2))
    (twoport_v1.V R vo (vo * / r3))
  = twoport_v1.V R (vo * (1 + r1 * (/ r2 + / r3))) (vo * (/ r2 + / r3)).
Proof.
  intros. unfold Es, Ep, twoport_v1.mv, twoport_v1.mm.
  cbn [twoport_v1.m11 twoport_v1.m12 twoport_v1.m21 twoport_v1.m22
       twoport_v1.v1 twoport_v1.v2].
  f_equal; ring.
Qed.

Lemma den_pos : forall r1 r2 r3, 0 < r1 -> 0 < r2 -> 0 < r3 ->
  0 < 1 + r1 * (/ r2 + / r3).
Proof.
  intros r1 r2 r3 H1 H2 H3.
  assert (A : 0 < / r2) by (apply Rinv_0_lt_compat; lra).
  assert (B : 0 < / r3) by (apply Rinv_0_lt_compat; lra).
  assert (C : 0 < r1 * (/ r2 + / r3)) by (apply Rmult_lt_0_compat; lra).
  lra.
Qed.

(* 2. output voltage from input voltage *)
Theorem output_from_input : forall E r1 r2 r3 vo,
  0 < r1 -> 0 < r2 -> 0 < r3 ->
  vo * (1 + r1 * (/ r2 + / r3)) = E -> vo = vout E r1 r2 r3.
Proof.
  intros E r1 r2 r3 vo H1 H2 H3 H. unfold vout. rewrite <- H.
  rewrite Rmult_assoc. rewrite Rinv_r.
  - ring.
  - apply Rgt_not_eq. apply den_pos; assumption.
Qed.

Lemma inv_sum_le : forall a x, 0 < a -> a <= x -> / x <= / a.
Proof. intros. apply Rinv_le_contravar; assumption. Qed.

(* 3. parallel resistance is bounded by its end points *)
Theorem par2_bounds : forall a1 a a2 b1 b b2,
  0 < a1 -> 0 < b1 -> a1 <= a <= a2 -> b1 <= b <= b2 ->
  par2 a1 b1 <= par2 a b <= par2 a2 b2.
Proof.
  intros a1 a a2 b1 b b2 Ha Hb [A1 A2] [B1 B2]. unfold par2.
  assert (P : 0 < / a2) by (apply Rinv_0_lt_compat; lra).
  assert (Q : 0 < / b2) by (apply Rinv_0_lt_compat; lra).
  assert (X1 : / a <= / a1) by (apply inv_sum_le; lra).
  assert (X2 : / a2 <= / a) by (apply inv_sum_le; lra).
  assert (Y1 : / b <= / b1) by (apply inv_sum_le; lra).
  assert (Y2 : / b2 <= / b) by (apply inv_sum_le; lra).
  split; apply Rinv_le_contravar; lra.
Qed.

Theorem par3_bounds : forall a1 a a2 b1 b b2 c1 c c2,
  0 < a1 -> 0 < b1 -> 0 < c1 ->
  a1 <= a <= a2 -> b1 <= b <= b2 -> c1 <= c <= c2 ->
  par3 a1 b1 c1 <= par3 a b c <= par3 a2 b2 c2.
Proof.
  intros a1 a a2 b1 b b2 c1 c c2 Ha Hb Hc [A1 A2] [B1 B2] [C1 C2].
  unfold par3.
  assert (P : 0 < / a2) by (apply Rinv_0_lt_compat; lra).
  assert (Q : 0 < / b2) by (apply Rinv_0_lt_compat; lra).
  assert (S : 0 < / c2) by (apply Rinv_0_lt_compat; lra).
  assert (X1 : / a <= / a1) by (apply inv_sum_le; lra).
  assert (X2 : / a2 <= / a) by (apply inv_sum_le; lra).
  assert (Y1 : / b <= / b1) by (apply inv_sum_le; lra).
  assert (Y2 : / b2 <= / b) by (apply inv_sum_le; lra).
  assert (Z1 : / c <= / c1) by (apply inv_sum_le; lra).
  assert (Z2 : / c2 <= / c) by (apply inv_sum_le; lra).
  split; apply Rinv_le_contravar; lra.
Qed.

(* 4. guaranteed range of the circuit output from ranges of the parts *)
Theorem vout_bounds : forall E1 E E2 a1 a a2 b1 b b2 c1 c c2,
  0 <= E1 -> 0 < a1 -> 0 < b1 -> 0 < c1 ->
  E1 <= E <= E2 -> a1 <= a <= a2 -> b1 <= b <= b2 -> c1 <= c <= c2 ->
  vout E1 a2 b1 c1 <= vout E a b c <= vout E2 a1 b2 c2.
Proof.
  intros E1 E E2 a1 a a2 b1 b b2 c1 c c2 HE Ha Hb Hc
         [E3 E4] [A1 A2] [B1 B2] [C1 C2].
  unfold vout.
  assert (P : 0 < / b2) by (apply Rinv_0_lt_compat; lra).
  assert (Q : 0 < / c2) by (apply Rinv_0_lt_compat; lra).
  assert (X1 : / b <= / b1) by (apply inv_sum_le; lra).
  assert (X2 : / b2 <= / b) by (apply inv_sum_le; lra).
  assert (Y1 : / c <= / c1) by (apply inv_sum_le; lra).
  assert (Y2 : / c2 <= / c) by (apply inv_sum_le; lra).
  assert (L : 1 + a1 * (/ b2 + / c2) <= 1 + a * (/ b + / c)).
  { apply Rplus_le_compat_l. apply Rmult_le_compat; lra. }
  assert (U : 1 + a * (/ b + / c) <= 1 + a2 * (/ b1 + / c1)).
  { apply Rplus_le_compat_l. apply Rmult_le_compat; lra. }
  assert (D1 : 0 < 1 + a1 * (/ b2 + / c2)) by (apply den_pos; lra).
  assert (D : 0 < 1 + a * (/ b + / c)) by (apply den_pos; lra).
  assert (I1 : / (1 + a2 * (/ b1 + / c1)) <= / (1 + a * (/ b + / c))).
  { apply Rinv_le_contravar; assumption. }
  assert (I2 : / (1 + a * (/ b + / c)) <= / (1 + a1 * (/ b2 + / c2))).
  { apply Rinv_le_contravar; assumption. }
  assert (N1 : 0 <= / (1 + a2 * (/ b1 + / c1))).
  { apply Rlt_le. apply Rinv_0_lt_compat. lra. }
  assert (N2 : 0 <= / (1 + a * (/ b + / c))).
  { apply Rlt_le. apply Rinv_0_lt_compat. lra. }
  split; apply Rmult_le_compat; lra.
Qed.

(* 5. voltage share of a selected series part x against the rest y *)
Theorem share_bounds : forall x1 x x2 y1 y y2,
  0 < x1 -> 0 < y1 -> x1 <= x <= x2 -> y1 <= y <= y2 ->
  share x1 y2 <= share x y <= share x2 y1.
Proof.
  intros x1 x x2 y1 y y2 Hx Hy [A1 A2] [B1 B2]. unfold share.
  assert (P : 0 < / x2) by (apply Rinv_0_lt_compat; lra).
  assert (Q : 0 < / x) by (apply Rinv_0_lt_compat; lra).
  assert (X1 : / x <= / x1) by (apply inv_sum_le; lra).
  assert (X2 : / x2 <= / x) by (apply inv_sum_le; lra).
  assert (L : y1 * / x2 <= y * / x) by (apply Rmult_le_compat; lra).
  assert (U : y * / x <= y2 * / x1) by (apply Rmult_le_compat; lra).
  assert (Z : 0 < y1 * / x2) by (apply Rmult_lt_0_compat; lra).
  split; apply Rinv_le_contravar; lra.
Qed.

Lemma below_inv : forall k s, 0 < s -> k * s < 1 -> k < / s.
Proof.
  intros k s Hs H. apply Rmult_lt_reg_r with s; [ exact Hs | ].
  rewrite Rinv_l; lra.
Qed.

(* 6. the two published three-parallel values lie outside what display
      rounding of the three parts allows *)
Theorem equal_set_outside : forall a b c,
  653/2 <= a <= 655/2 -> 651/2 <= b <= 653/2 -> 651/2 <= c <= 653/2 ->
  2163/20 < par3 a b c.
Proof.
  intros a b c Ha Hb Hc.
  apply Rlt_le_trans with (par3 (653/2) (651/2) (651/2)).
  - unfold par3.
    replace (/ (653/2)) with (2/653) by field.
    replace (/ (651/2)) with (2/651) by field.
    apply below_inv; lra.
  - apply (par3_bounds (653/2) a (655/2) (651/2) b (653/2)
             (651/2) c (653/2)); try assumption; lra.
Qed.

Theorem unequal_set_outside : forall a b c,
  197/2 <= a <= 199/2 -> 653/2 <= b <= 655/2 -> 1105/2 <= c <= 1107/2 ->
  133/2 < par3 a b c.
Proof.
  intros a b c Ha Hb Hc.
  apply Rlt_le_trans with (par3 (197/2) (653/2) (1105/2)).
  - unfold par3.
    replace (/ (197/2)) with (2/197) by field.
    replace (/ (653/2)) with (2/653) by field.
    replace (/ (1105/2)) with (2/1105) by field.
    apply below_inv; lra.
  - apply (par3_bounds (197/2) a (199/2) (653/2) b (655/2)
             (1105/2) c (1107/2)); try assumption; lra.
Qed.

Print Assumptions divider_state.
Print Assumptions output_from_input.
Print Assumptions par2_bounds.
Print Assumptions par3_bounds.
Print Assumptions vout_bounds.
Print Assumptions share_bounds.
Print Assumptions equal_set_outside.
Print Assumptions unequal_set_outside.
