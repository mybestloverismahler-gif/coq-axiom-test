(* audrec_v1.v 2026-12-29 : AUDREC038_WAVE_RATIO, T=[[1,1],[-1,1]],
   derived from the general 2x2 inverse of twoport_v1.
   State x = T (B,F): x1 = V or p, x2 = Z I or Za U.  Math only;
   the load law x1 = w x2 is a supplied premise, not derived. *)
Require Import Ring Field.
Require Import twoport_v1.

Section Audrec.
Variable K : Type.
Variables (k0 k1 : K) (add mul sub : K -> K -> K) (opp : K -> K)
          (div : K -> K -> K) (inv : K -> K).
Hypothesis Kf : field_theory k0 k1 add mul sub opp div inv (@eq K).
Add Field KF3 : Kf.
Hypothesis two : add k1 k1 <> k0.

Notation "x + y" := (add x y) : tp_scope.
Notation "x * y" := (mul x y) : tp_scope.
Notation "x - y" := (sub x y) : tp_scope.
Local Open Scope tp_scope.

Local Notation mat := (twoport_v1.mat K).
Local Notation vec := (twoport_v1.vec K).
Local Notation M := (twoport_v1.M K).
Local Notation V := (twoport_v1.V K).
Local Notation mm := (twoport_v1.mm K add mul).
Local Notation mv := (twoport_v1.mv K add mul).
Local Notation det := (twoport_v1.det K mul sub).
Local Notation minv := (twoport_v1.minv K mul sub opp div).
Local Notation idm := (twoport_v1.idm K k0 k1).
Local Notation x1 := (twoport_v1.v1 K).
Local Notation x2 := (twoport_v1.v2 K).

Lemma mv_id : forall x : vec, mv idm x = x.
Proof.
  intros [p q]. unfold twoport_v1.mv, twoport_v1.idm; simpl. f_equal; ring.
Qed.

(* general: an invertible two-port returns the other side's state *)
Theorem state_back : forall (T : mat) (x : vec),
  det T <> k0 -> mv (minv T) (mv T x) = x.
Proof.
  intros T x H.
  transitivity (mv (mm (minv T) T) x).
  { eapply twoport_v1.cascade; try exact Kf. }
  assert (E : mm (minv T) T = idm).
  { eapply twoport_v1.minv_l; try exact Kf; try exact H. }
  rewrite E. apply mv_id.
Qed.

Definition Tw : mat := M k1 k1 (opp k1) k1.
Definition state (g F : K) : vec := mv Tw (V (g * F) F).

Theorem det_Tw : det Tw = k1 + k1.
Proof. unfold twoport_v1.det, Tw; simpl. ring. Qed.

Theorem inv_explicit :
  minv Tw = M (div k1 (k1 + k1)) (div (opp k1) (k1 + k1))
              (div k1 (k1 + k1)) (div k1 (k1 + k1)).
Proof.
  unfold twoport_v1.minv. rewrite det_Tw. unfold Tw; simpl.
  apply twoport_v1.mat_eq; try reflexivity; field; (exact two || (intro Zz; apply two; rewrite <- Zz; ring)).
Qed.

Theorem ratio_from_state : forall g F, F <> k0 ->
  div (x1 (state g F) - x2 (state g F)) (x1 (state g F) + x2 (state g F)) = g.
Proof.
  intros g F HF.
  assert (Sm : x1 (state g F) + x2 (state g F) = (k1 + k1) * F).
  { unfold state, Tw, twoport_v1.mv; simpl. ring. }
  assert (D : x1 (state g F) - x2 (state g F) = (k1 + k1) * (g * F)).
  { unfold state, Tw, twoport_v1.mv; simpl. ring. }
  rewrite Sm, D. field. repeat split; assumption.
Qed.

Theorem load_state : forall w g F, w + k1 <> k0 ->
  g = div (w - k1) (w + k1) -> x1 (state g F) = w * x2 (state g F).
Proof.
  intros w g F Hw Hg. subst g.
  unfold state, Tw, twoport_v1.mv; simpl. field. exact Hw.
Qed.

(* the coefficient is forced by the load law, not only compatible with it *)
Theorem load_unique : forall w g F, w + k1 <> k0 -> F <> k0 ->
  x1 (state g F) = w * x2 (state g F) -> g = div (w - k1) (w + k1).
Proof.
  intros w g F Hw HF H.
  assert (E : (g * (w + k1) - (w - k1)) * F = k0).
  { transitivity (x1 (state g F) - w * x2 (state g F)).
    - unfold state, Tw, twoport_v1.mv; simpl. ring.
    - rewrite H. ring. }
  assert (Z : g * (w + k1) - (w - k1) = k0).
  { transitivity (div ((g * (w + k1) - (w - k1)) * F) F).
    - field. exact HF.
    - rewrite E. field. exact HF. }
  assert (P : g * (w + k1) = w - k1).
  { transitivity ((g * (w + k1) - (w - k1)) + (w - k1)).
    - ring.
    - rewrite Z. ring. }
  rewrite <- P. field. exact Hw.
Qed.

(* open load: the state inverse stays valid although w is undefined *)
Theorem open_load : forall F,
  mv (minv Tw) (V ((k1 + k1) * F) k0) = V F F.
Proof.
  intros F. rewrite inv_explicit. unfold twoport_v1.mv; simpl.
  f_equal; field; (exact two || (intro Zz; apply two; rewrite <- Zz; ring)).
Qed.

End Audrec.

(* real passive load: the guard w + 1 <> 0 is automatic *)
Require Import Reals Lra.
Open Scope R_scope.

Theorem passive_guard : forall Rl Z : R, 0 <= Rl -> 0 < Z -> Rl / Z + 1 <> 0.
Proof.
  intros Rl Z H0 H1. pose proof (Rle_mult_inv_pos Rl Z H0 H1).
  unfold Rdiv. lra.
Qed.

Print Assumptions state_back.
Print Assumptions det_Tw.
Print Assumptions inv_explicit.
Print Assumptions ratio_from_state.
Print Assumptions load_state.
Print Assumptions load_unique.
Print Assumptions open_load.
Print Assumptions passive_guard.
