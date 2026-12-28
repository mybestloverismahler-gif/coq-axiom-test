(* lmn_check_v1.v (2026-12-28)  実行前
   L の原文と修正候補の査定。原公理は変更せず、候補の採択もしない。
   事象: 2点 {a,b} の部分集合 *)
From Coq Require Import Reals Lra.
Open Scope R_scope.

Definition ev := (bool * bool)%type.
Definition uni (E F : ev) : ev := (orb (fst E) (fst F), orb (snd E) (snd F)).
Definition cap (E F : ev) : ev := (andb (fst E) (fst F), andb (snd E) (snd F)).
Definition emp : ev := (false, false).
Definition om : ev := (true, true).

Definition L_orig (P : ev -> R) := forall E F, P (uni E F) = P E + P F.
Definition L_disj (P : ev -> R) :=
  forall E F, cap E F = emp -> P (uni E F) = P E + P F.
Definition M_ax (P : ev -> R) := P om = 1.
Definition N_ax (P : ev -> R) := forall E, 0 <= P E.

(* 1. 原文の L と M は矛盾する (事象の型によらない) *)
Theorem lm_contradiction :
  forall (Ev : Type) (u : Ev -> Ev -> Ev) (W : Ev) (P : Ev -> R),
    u W W = W -> (forall E F, P (u E F) = P E + P F) -> P W = 1 -> False.
Proof.
  intros Ev u W P Hi HL HM. pose proof (HL W W) as H. rewrite Hi, HM in H. lra.
Qed.

(* 2. 原文の L だけでも、確率は全て 0 になる *)
Theorem l_orig_forces_zero :
  forall (Ev : Type) (u : Ev -> Ev -> Ev) (P : Ev -> R),
    (forall E, u E E = E) -> (forall E F, P (u E F) = P E + P F) ->
    forall E, P E = 0.
Proof.
  intros Ev u P Hi HL E. pose proof (HL E E) as H. rewrite Hi in H. lra.
Qed.

(* 3. 候補は原文より弱い (新しい主張を足していない) *)
Theorem disj_is_weaker : forall P, L_orig P -> L_disj P.
Proof. intros P H E F _. apply H. Qed.

(* 4. 候補 + M + N は矛盾しない *)
Definition p_half (E : ev) : R :=
  (if fst E then 1 / 2 else 0) + (if snd E then 1 / 2 else 0).

Theorem lmn_consistent : L_disj p_half /\ M_ax p_half /\ N_ax p_half.
Proof.
  split; [ | split ].
  - intros [[] []] [[] []] H; unfold cap, emp in H; simpl in H;
      try discriminate; unfold p_half, uni; simpl; lra.
  - unfold M_ax, p_half, om. simpl. lra.
  - intros [[] []]; unfold p_half; simpl; lra.
Qed.

(* 5. 独立性: 1つだけ破れる模型 *)
Definition p_top (E : ev) : R := if andb (fst E) (snd E) then 1 else 0.
Theorem indep_L : M_ax p_top /\ N_ax p_top /\ ~ L_disj p_top.
Proof.
  split; [ | split ].
  - unfold M_ax, p_top, om. reflexivity.
  - intros [[] []]; unfold p_top; simpl; lra.
  - intro H. pose proof (H (true, false) (false, true) eq_refl) as K.
    unfold p_top, uni in K. simpl in K. lra.
Qed.

Definition p_zero (E : ev) : R := 0.
Theorem indep_M : L_disj p_zero /\ N_ax p_zero /\ ~ M_ax p_zero.
Proof.
  split; [ | split ].
  - intros E F _. unfold p_zero. lra.
  - intro E. unfold p_zero. lra.
  - unfold M_ax, p_zero. lra.
Qed.

Definition p_neg (E : ev) : R :=
  (if fst E then - (1) else 0) + (if snd E then 2 else 0).
Theorem indep_N : L_disj p_neg /\ M_ax p_neg /\ ~ N_ax p_neg.
Proof.
  split; [ | split ].
  - intros [[] []] [[] []] H; unfold cap, emp in H; simpl in H;
      try discriminate; unfold p_neg, uni; simpl; lra.
  - unfold M_ax, p_neg, om. simpl. lra.
  - intro H. pose proof (H (true, false)) as K. unfold p_neg in K. simpl in K. lra.
Qed.

Print Assumptions lm_contradiction.
Print Assumptions lmn_consistent.
Print Assumptions indep_L.
Print Assumptions indep_M.
Print Assumptions indep_N.
