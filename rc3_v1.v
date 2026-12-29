(* rc3_v1.v 2026-12-29 : one closed circuit, a three-stage RC low pass.
   node laws <-> operator chain <-> output, and the way back.
   Builds on twoport_v1, twoport_v2.  Math only: Ohm, KCL and the
   capacitor law i = s v are modelling assumptions, not proved here. *)
Require Import Reals Lra Ring Field.
Require twoport_v1.
Require Import twoport_v2.

Declare Scope rc_scope.

Section Circuit.
Variable K : Type.
Variables (k0 k1 : K) (add mul sub : K -> K -> K) (opp : K -> K)
          (div : K -> K -> K) (inv : K -> K).
Hypothesis Kf : field_theory k0 k1 add mul sub opp div inv (@eq K).
Add Field KFrc : Kf.

Notation "x + y" := (add x y) : rc_scope.
Notation "x * y" := (mul x y) : rc_scope.
Notation "x - y" := (sub x y) : rc_scope.
Local Open Scope rc_scope.

Definition n2 := k1 + k1.
Definition n3 := k1 + k1 + k1.
Definition n5 := k1 + k1 + k1 + k1 + k1.
Definition n6 := k1 + k1 + k1 + k1 + k1 + k1.
Definition D2 (s : K) := k1 + n3 * s + s * s.
Definition D3 (s : K) := k1 + n6 * s + n5 * (s * s) + s * s * s.

(* node laws of the open-ended three-stage ladder, s = s R C *)
Definition kcl (s V0 V1 V2 V3 : K) :=
  V0 - V1 = s * V1 + (V1 - V2) /\
  V1 - V2 = s * V2 + (V2 - V3) /\
  V2 - V3 = s * V3.

(* C1. the node laws are equivalent to the node voltage operators *)
Theorem kcl_solve : forall s V0 V1 V2 V3,
  kcl s V0 V1 V2 V3 <->
  V2 = (k1 + s) * V3 /\ V1 = D2 s * V3 /\ V0 = D3 s * V3.
Proof.
  intros s V0 V1 V2 V3. unfold kcl. split.
  - intros (E1 & E2 & E3).
    assert (H2 : V2 = (k1 + s) * V3).
    { transitivity (V3 + (V2 - V3)); [ ring | rewrite E3; ring ]. }
    assert (H1 : V1 = D2 s * V3).
    { transitivity (V2 + (V1 - V2)); [ ring | ].
      rewrite E2. rewrite H2. unfold D2, n3. ring. }
    assert (H0 : V0 = D3 s * V3).
    { transitivity (V1 + (V0 - V1)); [ ring | ].
      rewrite E1. rewrite H1. rewrite H2. unfold D2, D3, n3, n5, n6. ring. }
    repeat split; assumption.
  - intros (H2 & H1 & H0). subst V0. subst V1. subst V2.
    unfold D2, D3, n3, n5, n6. repeat split; ring.
Qed.

(* C2. for every input there is exactly one output *)
Theorem node_unique : forall s V0 V1 V2 V3,
  D3 s <> k0 -> kcl s V0 V1 V2 V3 -> V3 = div V0 (D3 s).
Proof.
  intros s V0 V1 V2 V3 HD H. apply kcl_solve in H.
  destruct H as (_ & _ & H0). rewrite H0. field. exact HD.
Qed.

Theorem node_exists : forall s V0,
  D3 s <> k0 -> exists V1 V2 V3, kcl s V0 V1 V2 V3.
Proof.
  intros s V0 HD.
  exists (D2 s * div V0 (D3 s)), ((k1 + s) * div V0 (D3 s)), (div V0 (D3 s)).
  apply kcl_solve. repeat split. field. exact HD.
Qed.

(* C3. one stage = series R then shunt C ; three stages = the circuit *)
Definition stage (s : K) := twoport_v1.M K (k1 + s) k1 s k1.

Theorem stage_is_series_shunt : forall s,
  twoport_v1.mm K add mul (twoport_v1.M K k1 k1 k0 k1)
                          (twoport_v1.M K k1 k0 s k1) = stage s.
Proof.
  intro s. unfold stage.
  cbv beta iota delta [twoport_v1.mm twoport_v1.m11 twoport_v1.m12
                       twoport_v1.m21 twoport_v1.m22].
  f_equal; ring.
Qed.

Theorem chain_state : forall s V3,
  twoport_v1.mv K add mul (stage s)
   (twoport_v1.mv K add mul (stage s)
     (twoport_v1.mv K add mul (stage s) (twoport_v1.V K V3 k0)))
  = twoport_v1.V K (D3 s * V3) (s * (n3 + (n2 + n2) * s + s * s) * V3).
Proof.
  intros s V3. unfold D3, n2, n3, n5, n6.
  cbv beta iota delta [stage twoport_v1.mv twoport_v1.m11 twoport_v1.m12
                       twoport_v1.m21 twoport_v1.m22 twoport_v1.v1
                       twoport_v1.v2].
  f_equal; ring.
Qed.

(* C4. the way back: each stage can be undone *)
Theorem stage_back : forall s x,
  twoport_v1.mv K add mul (twoport_v1.M K k1 (opp k1) (opp s) (k1 + s))
    (twoport_v1.mv K add mul (stage s) x) = x.
Proof.
  intros s [a b].
  cbv beta iota delta [stage twoport_v1.mv twoport_v1.m11 twoport_v1.m12
                       twoport_v1.m21 twoport_v1.m22 twoport_v1.v1
                       twoport_v1.v2].
  f_equal; ring.
Qed.

(* C5. connecting stages is not multiplying isolated stages *)
Theorem loading_term : forall s,
  D3 s - (k1 + s) * (k1 + s) * (k1 + s) = s * (n3 + n2 * s).
Proof. intro s. unfold D3, n2, n3, n5, n6. ring. Qed.

End Circuit.

Local Open Scope R_scope.

Definition Q3u (u : R) := 1 + 26 * u + 13 * (u * u) + u * u * u.
Definition Q3 (y : R) := Q3u (y * y).
Definition norm2 (z : Cx) := re z * re z + im z * im z.

(* C6. sinusoidal drive: s = i y with y = w R C *)
Theorem D3_value : forall y,
  D3 Cx C1 Cadd Cmul (mkC 0 y) = mkC (1 - 5 * (y * y)) (6 * y - y * y * y).
Proof.
  intro y.
  cbv beta iota delta [D3 n5 n6 Cadd Cmul C1 re im].
  apply Cx_eq; ring.
Qed.

Theorem D3_norm : forall y, norm2 (D3 Cx C1 Cadd Cmul (mkC 0 y)) = Q3 y.
Proof.
  intro y. rewrite D3_value. unfold norm2, Q3, Q3u. cbn [re im]. ring.
Qed.

Lemma Q3_ge1 : forall y, 1 <= Q3 y.
Proof.
  intro y. unfold Q3, Q3u.
  assert (U : 0 <= y * y).
  { pose proof (Rle_0_sqr y) as S. unfold Rsqr in S. exact S. }
  assert (V : 0 <= (y * y) * (y * y)) by (apply Rmult_le_pos; lra).
  assert (W : 0 <= (y * y) * (y * y) * (y * y))
    by (apply Rmult_le_pos; lra).
  lra.
Qed.

(* C7. the denominator never vanishes: no frequency stops the circuit *)
Theorem D3_nonzero : forall y, D3 Cx C1 Cadd Cmul (mkC 0 y) <> C0.
Proof.
  intros y E. apply (f_equal norm2) in E. rewrite D3_norm in E.
  unfold norm2, C0 in E. cbn [re im] in E.
  pose proof (Q3_ge1 y). lra.
Qed.

Theorem output_complex : forall y V0 V1 V2 V3,
  kcl Cx Cadd Cmul Csub (mkC 0 y) V0 V1 V2 V3 ->
  V3 = Cdiv V0 (D3 Cx C1 Cadd Cmul (mkC 0 y)).
Proof.
  intros y V0 V1 V2 V3 H.
  eapply node_unique; try exact Cx_field; try apply D3_nonzero; exact H.
Qed.

Lemma sq_le : forall a b, 0 <= a -> a <= b -> a * a <= b * b.
Proof. intros. apply Rmult_le_compat; lra. Qed.

Lemma Q3_mono : forall a b, 0 <= a -> a <= b -> Q3 a <= Q3 b.
Proof.
  intros a b Ha Hab. unfold Q3, Q3u.
  assert (U : a * a <= b * b) by (apply sq_le; assumption).
  assert (P : 0 <= a * a).
  { pose proof (Rle_0_sqr a) as S. unfold Rsqr in S. exact S. }
  assert (V : (a * a) * (a * a) <= (b * b) * (b * b))
    by (apply sq_le; assumption).
  assert (P2 : 0 <= (a * a) * (a * a)) by (apply Rmult_le_pos; lra).
  assert (W : (a * a) * (a * a) * (a * a) <= (b * b) * (b * b) * (b * b))
    by (apply Rmult_le_compat; lra).
  lra.
Qed.

(* C8. guaranteed range of the squared gain from ranges of R and C *)
Theorem gain_bounds : forall w Ra r Rb Ka c Kb,
  0 <= w -> 0 <= Ra -> Ra <= r <= Rb -> 0 <= Ka -> Ka <= c <= Kb ->
  / Q3 (w * Rb * Kb) <= / Q3 (w * r * c) <= / Q3 (w * Ra * Ka).
Proof.
  intros w Ra r Rb Ka c Kb Hw HR [A1 A2] HK [B1 B2].
  assert (P1 : 0 <= w * Ra) by (apply Rmult_le_pos; lra).
  assert (P2 : w * Ra <= w * r) by (apply Rmult_le_compat_l; lra).
  assert (P3 : 0 <= w * r) by lra.
  assert (P4 : w * r <= w * Rb) by (apply Rmult_le_compat_l; lra).
  assert (L : w * Ra * Ka <= w * r * c) by (apply Rmult_le_compat; lra).
  assert (U : w * r * c <= w * Rb * Kb) by (apply Rmult_le_compat; lra).
  assert (Z : 0 <= w * Ra * Ka) by (apply Rmult_le_pos; lra).
  assert (Z2 : 0 <= w * r * c) by lra.
  pose proof (Q3_ge1 (w * Ra * Ka)) as G1.
  pose proof (Q3_ge1 (w * r * c)) as G2.
  split; apply Rinv_le_contravar; try lra; apply Q3_mono; assumption.
Qed.

(* C9. the way back: the output gain determines y = w R C uniquely *)
Lemma Q3_strict : forall a b, 0 <= a -> a < b -> Q3 a < Q3 b.
Proof.
  intros a b Ha Hab. unfold Q3, Q3u.
  assert (P : 0 <= a * a).
  { pose proof (Rle_0_sqr a) as S. unfold Rsqr in S. exact S. }
  assert (U : a * a < b * b) by (apply Rmult_le_0_lt_compat; lra).
  assert (V : (a * a) * (a * a) <= (b * b) * (b * b))
    by (apply sq_le; lra).
  assert (P2 : 0 <= (a * a) * (a * a)) by (apply Rmult_le_pos; lra).
  assert (W : (a * a) * (a * a) * (a * a) <= (b * b) * (b * b) * (b * b))
    by (apply Rmult_le_compat; lra).
  lra.
Qed.

Theorem gain_identifies : forall a b,
  0 <= a -> 0 <= b -> Q3 a = Q3 b -> a = b.
Proof.
  intros a b Ha Hb E.
  destruct (Rtotal_order a b) as [H | [H | H]].
  - pose proof (Q3_strict a b Ha H). lra.
  - exact H.
  - pose proof (Q3_strict b a Hb H). lra.
Qed.

(* C10. the loaded circuit attenuates more than three isolated stages *)
Theorem loading_attenuates : forall y, y <> 0 ->
  (1 + y * y) * (1 + y * y) * (1 + y * y) < Q3 y.
Proof.
  intros y H. unfold Q3, Q3u.
  assert (U : 0 < y * y).
  { pose proof (Rsqr_pos_lt y H) as S. unfold Rsqr in S. exact S. }
  assert (V : 0 < (y * y) * (y * y)) by (apply Rmult_lt_0_compat; lra).
  replace ((1 + y * y) * (1 + y * y) * (1 + y * y))
    with (1 + 3 * (y * y) + 3 * ((y * y) * (y * y))
          + (y * y) * (y * y) * (y * y)) by ring.
  lra.
Qed.

Print Assumptions kcl_solve.
Print Assumptions node_unique.
Print Assumptions node_exists.
Print Assumptions stage_is_series_shunt.
Print Assumptions chain_state.
Print Assumptions stage_back.
Print Assumptions loading_term.
Print Assumptions D3_value.
Print Assumptions D3_norm.
Print Assumptions D3_nonzero.
Print Assumptions output_complex.
Print Assumptions gain_bounds.
Print Assumptions gain_identifies.
Print Assumptions loading_attenuates.
