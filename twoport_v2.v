(* twoport_v2.v 2026-12-29 : lines of one family measured through unknown
   end networks A, B.  Builds on twoport_v1.  Math only. *)
Require Import Ring Field.
Require Import twoport_v1.

Section Lines.
Variable K : Type.
Variables (k0 k1 : K) (add mul sub : K -> K -> K) (opp : K -> K)
          (div : K -> K -> K) (inv : K -> K).
Hypothesis Kf : field_theory k0 k1 add mul sub opp div inv (@eq K).
Add Field KF2 : Kf.

Notation "x + y" := (add x y) : tp_scope.
Notation "x * y" := (mul x y) : tp_scope.
Local Open Scope tp_scope.

Local Notation mat := (twoport_v1.mat K).
Local Notation M := (twoport_v1.M K).
Local Notation mm := (twoport_v1.mm K add mul).
Local Notation det := (twoport_v1.det K mul sub).
Local Notation minv := (twoport_v1.minv K mul sub opp div).
Local Notation idm := (twoport_v1.idm K k0 k1).

Lemma asc : forall A B C : mat, mm (mm A B) C = mm A (mm B C).
Proof. intros. eapply twoport_v1.mm_assoc; try exact Kf. Qed.
Lemma idl : forall A : mat, mm idm A = A.
Proof. intros. eapply twoport_v1.mm_id_l; try exact Kf. Qed.
Lemma idr : forall A : mat, mm A idm = A.
Proof. intros. eapply twoport_v1.mm_id_r; try exact Kf. Qed.
Lemma invr : forall A : mat, det A <> k0 -> mm A (minv A) = idm.
Proof. intros A H. eapply twoport_v1.minv_r; try exact Kf; try exact H. Qed.
Lemma invl : forall A : mat, det A <> k0 -> mm (minv A) A = idm.
Proof. intros A H. eapply twoport_v1.minv_l; try exact Kf; try exact H. Qed.
Lemma dm : forall A B : mat, det (mm A B) = det A * det B.
Proof. intros. eapply twoport_v1.det_mm; try exact Kf. Qed.

Definition diag (a b : K) : mat := M a k0 k0 b.
Definition sim (A E : mat) : mat := mm A (mm E (minv A)).

Lemma diag_mm : forall a b c d, mm (diag a b) (diag c d) = diag (a * c) (b * d).
Proof.
  intros. unfold diag, twoport_v1.mm; simpl.
  apply twoport_v1.mat_eq; ring.
Qed.

(* predict a third line from line 1 and the pair operator; B is never needed *)
Theorem predict : forall A B D1 D2 : mat,
  det A <> k0 -> det D1 <> k0 ->
  mm (sim A (mm D2 (minv D1))) (mm A (mm D1 B)) = mm A (mm D2 B).
Proof.
  intros A B D1 D2 HA H1. unfold sim. rewrite !asc.
  rewrite <- (asc (minv A) A). rewrite (invl _ HA). rewrite idl.
  rewrite <- (asc (minv D1) D1). rewrite (invl _ H1). rewrite idl.
  reflexivity.
Qed.

Theorem eig : forall A E : mat, det A <> k0 -> mm (sim A E) A = mm A E.
Proof.
  intros A E HA. unfold sim. rewrite !asc.
  rewrite (invl _ HA). rewrite idr. reflexivity.
Qed.

Lemma sim_mm : forall A E F : mat,
  det A <> k0 -> mm (sim A E) (sim A F) = sim A (mm E F).
Proof.
  intros A E F HA. unfold sim. rewrite !asc.
  rewrite <- (asc (minv A) A). rewrite (invl _ HA). rewrite idl.
  reflexivity.
Qed.

(* pair operators from different line pairs commute *)
Theorem commute : forall (A : mat) a b c d, det A <> k0 ->
  mm (sim A (diag a b)) (sim A (diag c d))
  = mm (sim A (diag c d)) (sim A (diag a b)).
Proof.
  intros A a b c d HA. rewrite !(sim_mm A) by exact HA. rewrite !diag_mm.
  replace (a * c) with (c * a) by ring.
  replace (b * d) with (d * b) by ring.
  reflexivity.
Qed.

Fixpoint mpow (X : mat) (n : nat) : mat :=
  match n with O => idm | S m => mm X (mpow X m) end.
Fixpoint pw (a : K) (n : nat) : K :=
  match n with O => k1 | S m => a * pw a m end.

Lemma sim_pow : forall A E n, det A <> k0 -> mpow (sim A E) n = sim A (mpow E n).
Proof.
  intros A E n HA. induction n as [| n IH]; cbn [mpow].
  - unfold sim. rewrite idl. rewrite (invr _ HA). reflexivity.
  - rewrite IH. apply sim_mm. exact HA.
Qed.

Lemma diag_pow : forall a b n, mpow (diag a b) n = diag (pw a n) (pw b n).
Proof.
  intros a b n. induction n as [| n IH]; cbn [mpow pw].
  - reflexivity.
  - rewrite IH. apply diag_mm.
Qed.

(* n steps of the same length difference *)
Theorem predict_n : forall (A B D1 : mat) a b n, det A <> k0 ->
  mm (mpow (sim A (diag a b)) n) (mm A (mm D1 B))
  = mm A (mm (mm (diag (pw a n) (pw b n)) D1) B).
Proof.
  intros A B D1 a b n HA. rewrite (sim_pow _ _ _ HA). rewrite diag_pow.
  unfold sim. rewrite !asc.
  rewrite <- (asc (minv A) A). rewrite (invl _ HA). rewrite idl.
  reflexivity.
Qed.

(* the end network A drops out of the determinant *)
Theorem det_sim : forall A E : mat, det A <> k0 -> det (sim A E) = det E.
Proof.
  intros A E HA. unfold sim. rewrite !dm.
  transitivity ((det A * det (minv A)) * det E); [ ring | ].
  rewrite <- dm. rewrite (invr _ HA).
  replace (det idm) with k1
    by (unfold twoport_v1.det, twoport_v1.idm; simpl; ring).
  ring.
Qed.

Lemma scal_comm : forall u (X : mat), mm (diag u u) X = mm X (diag u u).
Proof.
  intros u [p q r s]. unfold diag, twoport_v1.mm; simpl.
  apply twoport_v1.mat_eq; ring.
Qed.

(* equal eigenvalues: the observation carries no information about A *)
Theorem degenerate : forall (A : mat) u, det A <> k0 ->
  sim A (diag u u) = diag u u.
Proof.
  intros A u HA. unfold sim. rewrite scal_comm. rewrite <- asc.
  rewrite (invr _ HA). apply idl.
Qed.

End Lines.

(* complex numbers built from Coq's reals, so the above applies to phasors *)
Require Import Reals.
Open Scope R_scope.

Record Cx : Type := mkC { re : R; im : R }.
Definition C0 := mkC 0 0.
Definition C1 := mkC 1 0.
Definition Cadd x y := mkC (re x + re y) (im x + im y).
Definition Copp x := mkC (- re x) (- im x).
Definition Csub x y := Cadd x (Copp y).
Definition Cmul x y :=
  mkC (re x * re y - im x * im y) (re x * im y + im x * re y).
Definition Cinv x :=
  mkC (re x / (re x * re x + im x * im x))
      (- im x / (re x * re x + im x * im x)).
Definition Cdiv x y := Cmul x (Cinv y).

Lemma Cx_eq : forall a b c d : R, a = c -> b = d -> mkC a b = mkC c d.
Proof. intros. subst. reflexivity. Qed.

Lemma Cx_field : field_theory C0 C1 Cadd Cmul Csub Copp Cdiv Cinv (@eq Cx).
Proof.
  constructor.
  - constructor; intros;
      repeat match goal with z : Cx |- _ => destruct z end;
      unfold Csub, Cadd, Cmul, Copp, C0, C1; simpl;
      try reflexivity; apply Cx_eq; ring.
  - intro H. apply (f_equal re) in H. simpl in H. apply R1_neq_R0. exact H.
  - intros. reflexivity.
  - intros [a b] H.
    assert (N : a * a + b * b <> 0).
    { intro E. apply Rplus_sqr_eq_0 in E. destruct E. subst. apply H. reflexivity. }
    unfold Cmul, Cinv, C1; simpl. apply Cx_eq; field;
      (exact N || (intro Z; apply N; rewrite <- Z; ring)).
Qed.

Theorem predict_complex : forall A B D1 D2 : twoport_v1.mat Cx,
  twoport_v1.det Cx Cmul Csub A <> C0 ->
  twoport_v1.det Cx Cmul Csub D1 <> C0 ->
  twoport_v1.mm Cx Cadd Cmul
    (sim Cx Cadd Cmul Csub Copp Cdiv A
       (twoport_v1.mm Cx Cadd Cmul D2
          (twoport_v1.minv Cx Cmul Csub Copp Cdiv D1)))
    (twoport_v1.mm Cx Cadd Cmul A (twoport_v1.mm Cx Cadd Cmul D1 B))
  = twoport_v1.mm Cx Cadd Cmul A (twoport_v1.mm Cx Cadd Cmul D2 B).
Proof. intros. eapply predict; try exact Cx_field; assumption. Qed.

Print Assumptions predict.
Print Assumptions eig.
Print Assumptions commute.
Print Assumptions predict_n.
Print Assumptions det_sim.
Print Assumptions degenerate.
Print Assumptions Cx_field.
Print Assumptions predict_complex.
