(* level_v1.v 2026-12-30 : on upper_v2 (referenced, not copied).
   A guarantee (fraction q of a reference power S) that keeps the same form
   after one more level of connection, with wiring resistance. No new axiom. *)
From Coq Require Import Reals Lra List.
Require Import upper_v2.
Import ListNotations.
Local Open Scope R_scope.

(* a child = ((curve, its operating point), its reference power) *)
Definition child := (((R -> R) * R) * R)%type.
Fixpoint refsum (l : list child) : R :=
  match l with [] => 0 | c :: r => snd c + refsum r end.
Definition held (q : R) (c : child) :=
  q * snd c <= snd (fst c) * fst (fst c) (snd (fst c)).
Definition fits (hi m M : R) (e : (R -> R) * R) :=
  sdec 0 hi (fst e) /\ m <= snd e /\ snd e <= M /\ snd e <= hi /\
  0 <= fst e (snd e).

Lemma ref_le_best : forall q l, Forall (held q) l ->
  q * refsum l <= best (map fst l).
Proof.
  intros q l H. induction H as [| c r Hc Hr IH]; simpl.
  - lra.
  - unfold held in Hc. lra.
Qed.

Lemma fits_mismatch : forall hi m M l, 0 <= m -> Forall (fits hi m M) l ->
  m * best l <= M * (m * total l m).
Proof.
  intros hi m M l Hm H. apply (mismatch_lower hi); [exact Hm |].
  induction H as [| e r He Hr IH]; [constructor |].
  constructor; [| exact IH].
  destruct He as [A [B [C [D E]]]].
  split; [exact A |]. split; [split; assumption |]. split; assumption.
Qed.

(* one level: children hold q  ==>  the node holds q * m / M *)
Theorem level_step : forall hi m M q l, 0 <= m -> 0 < M ->
  Forall (held q) l -> Forall (fits hi m M) (map fst l) ->
  q * m / M * refsum l <= m * total (map fst l) m.
Proof.
  intros hi m M q l Hm HM Hq Hf.
  pose proof (ref_le_best q l Hq) as A.
  pose proof (fits_mismatch hi m M (map fst l) Hm Hf) as B.
  assert (C : m * (q * refsum l) <= m * best (map fst l))
    by (apply Rmult_le_compat_l; assumption).
  apply Rmult_le_reg_l with M; [exact HM |].
  replace (M * (q * m / M * refsum l)) with (m * (q * refsum l))
    by (field; apply Rgt_not_eq; exact HM).
  lra.
Qed.

(* the same with a wiring loss r * J * J; the result is again a fraction.
   series: J = m (common current). parallel: J = total current at m. *)
Theorem level_wired : forall hi m M q r J l, 0 <= m -> 0 < M ->
  0 < refsum l -> Forall (held q) l -> Forall (fits hi m M) (map fst l) ->
  (q * m / M - r * J * J / refsum l) * refsum l
    <= m * total (map fst l) m - r * J * J.
Proof.
  intros hi m M q r J l Hm HM HS Hq Hf.
  pose proof (level_step hi m M q l Hm HM Hq Hf) as A.
  replace ((q * m / M - r * J * J / refsum l) * refsum l)
    with (q * m / M * refsum l - r * J * J)
    by (field; repeat split; apply Rgt_not_eq; assumption).
  lra.
Qed.

(* the guarantee passes to the maximum power point of the node, which is the
   operating point the next level needs *)
Theorem to_next_level : forall hi m w qS (F : R -> R), 0 <= m <= hi ->
  qS <= m * F m -> (forall v, 0 <= v <= hi -> v * F v <= w * F w) ->
  qS <= w * F w.
Proof.
  intros hi m w qS F Hm H Max. apply Rle_trans with (m * F m); [exact H |].
  apply Max. exact Hm.
Qed.

Print Assumptions level_wired.
Print Assumptions to_next_level.
