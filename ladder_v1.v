(* ladder_v1.v 2026-12-29 : resistor ladders with any number of stages,
   link to finite normalization (frozen use H001 / guard H005), error
   growth, and the flow-sign flip of AUDREC-037.  Math only: element
   matrices are modelling assumptions (Ohm, KVL, KCL), not proved here. *)
Require Import Reals Lra List Ring Field.
Require twoport_v1.
Import ListNotations.
Local Open Scope R_scope.

Notation mk := (twoport_v1.M R).
Notation mul := (twoport_v1.mm R Rplus Rmult).

Inductive stage : Type := Ser (r : R) | Sh (g : R).
Definition smat (s : stage) :=
  match s with Ser r => mk 1 r 0 1 | Sh g => mk 1 0 g 1 end.
Definition val (s : stage) := match s with Ser r => r | Sh g => g end.
Definition nonneg (s : stage) := 0 <= val s.
Fixpoint chain (l : list stage) : twoport_v1.mat R :=
  match l with
  | [] => mk 1 0 0 1
  | s :: t => mul (smat s) (chain t)
  end.

Definition good (X : twoport_v1.mat R) :=
  let (p, q, u, v) := X in 1 <= p /\ 0 <= q /\ 0 <= u /\ 1 <= v.
Definition mle (X Y : twoport_v1.mat R) :=
  let (p, q, u, v) := X in
  let (p', q', u', v') := Y in p <= p' /\ q <= q' /\ u <= u' /\ v <= v'.
Inductive sle : stage -> stage -> Prop :=
  | ser_le : forall r r', 0 <= r <= r' -> sle (Ser r) (Ser r')
  | sh_le : forall g g', 0 <= g <= g' -> sle (Sh g) (Sh g').

Lemma ser_step : forall r p q u v,
  mul (smat (Ser r)) (mk p q u v) = mk (p + r * u) (q + r * v) u v.
Proof.
  intros.
  cbv beta iota delta [smat twoport_v1.mm twoport_v1.m11 twoport_v1.m12
                       twoport_v1.m21 twoport_v1.m22].
  f_equal; ring.
Qed.

Lemma sh_step : forall g p q u v,
  mul (smat (Sh g)) (mk p q u v) = mk p q (g * p + u) (g * q + v).
Proof.
  intros.
  cbv beta iota delta [smat twoport_v1.mm twoport_v1.m11 twoport_v1.m12
                       twoport_v1.m21 twoport_v1.m22].
  f_equal; ring.
Qed.

(* 1. monotonicity for any number of stages *)
Theorem chain_mono : forall lo hi, Forall2 sle lo hi ->
  mle (chain lo) (chain hi) /\ good (chain lo).
Proof.
  intros lo hi H. induction H as [| s s' l l' Hs Hl IH].
  - cbn [chain]. cbv beta iota delta [mle good]. repeat split; lra.
  - destruct IH as [M G]. cbn [chain].
    revert M G.
    destruct (chain l) as [p q u v]. destruct (chain l') as [p' q' u' v'].
    intros M G.
    cbv beta iota delta [mle] in M. cbv beta iota delta [good] in G.
    destruct M as (M1 & M2 & M3 & M4). destruct G as (G1 & G2 & G3 & G4).
    destruct Hs as [r r' [Hr1 Hr2] | g g' [Hg1 Hg2]].
    + rewrite !ser_step. cbv beta iota delta [mle good].
      assert (X1 : r * u <= r' * u') by (apply Rmult_le_compat; lra).
      assert (X2 : r * v <= r' * v') by (apply Rmult_le_compat; lra).
      assert (Z1 : 0 <= r * u) by (apply Rmult_le_pos; lra).
      assert (Z2 : 0 <= r * v) by (apply Rmult_le_pos; lra).
      repeat split; lra.
    + rewrite !sh_step. cbv beta iota delta [mle good].
      assert (X1 : g * p <= g' * p') by (apply Rmult_le_compat; lra).
      assert (X2 : g * q <= g' * q') by (apply Rmult_le_compat; lra).
      assert (Z1 : 0 <= g * p) by (apply Rmult_le_pos; lra).
      assert (Z2 : 0 <= g * q) by (apply Rmult_le_pos; lra).
      repeat split; lra.
Qed.

(* 2. every ladder whose parts lie in the ranges is enclosed *)
Theorem chain_enclosure : forall lo x hi,
  Forall2 sle lo x -> Forall2 sle x hi ->
  mle (chain lo) (chain x) /\ mle (chain x) (chain hi).
Proof.
  intros lo x hi H1 H2.
  destruct (chain_mono lo x H1) as [A _].
  destruct (chain_mono x hi H2) as [B _].
  split; assumption.
Qed.

(* 3. determinant one for every ladder *)
Theorem det_chain : forall l,
  twoport_v1.det R Rmult Rminus (chain l) = 1.
Proof.
  induction l as [| s t IH].
  - cbn [chain].
    cbv beta iota delta [twoport_v1.det twoport_v1.m11 twoport_v1.m12
                         twoport_v1.m21 twoport_v1.m22].
    ring.
  - cbn [chain]. revert IH. destruct (chain t) as [p q u v]. intro IH.
    cbv beta iota delta [twoport_v1.det twoport_v1.m11 twoport_v1.m12
                         twoport_v1.m21 twoport_v1.m22] in IH.
    destruct s as [r | g]; [ rewrite ser_step | rewrite sh_step ];
      cbv beta iota delta [twoport_v1.det twoport_v1.m11 twoport_v1.m12
                           twoport_v1.m21 twoport_v1.m22];
      (transitivity (p * v - q * u); [ ring | exact IH ]).
Qed.

Definition a11 (X : twoport_v1.mat R) := let (p, _, _, _) := X in p.
Definition a12 (X : twoport_v1.mat R) := let (_, q, _, _) := X in q.

(* 4. guaranteed range of the loaded output of any ladder *)
Theorem ladder_output_bounds : forall lo x hi gl G gh E1 E E2 vo,
  Forall2 sle lo x -> Forall2 sle x hi ->
  0 <= gl -> gl <= G <= gh -> 0 <= E1 -> E1 <= E <= E2 ->
  vo * (a11 (chain x) + a12 (chain x) * G) = E ->
  E1 * / (a11 (chain hi) + a12 (chain hi) * gh)
    <= vo <=
  E2 * / (a11 (chain lo) + a12 (chain lo) * gl).
Proof.
  intros lo x hi gl G gh E1 E E2 vo H1 H2 Hgl [HG1 HG2] HE [HE1 HE2] H.
  destruct (chain_mono lo x H1) as [M1 G1].
  destruct (chain_mono x hi H2) as [M2 G2].
  revert M1 G1 M2 G2 H.
  destruct (chain lo) as [p q u v]. destruct (chain x) as [p' q' u' v'].
  destruct (chain hi) as [p'' q'' u'' v''].
  intros M1 G1 M2 G2 H.
  cbv beta iota delta [mle] in M1, M2. cbv beta iota delta [good] in G1, G2.
  cbv beta iota delta [a11 a12] in H.
  cbv beta iota delta [a11 a12].
  destruct M1 as (A1 & A2 & _ & _). destruct M2 as (B1 & B2 & _ & _).
  destruct G1 as (C1 & C2 & _ & _). destruct G2 as (D1 & D2 & _ & _).
  assert (L : q * gl <= q' * G) by (apply Rmult_le_compat; lra).
  assert (U : q' * G <= q'' * gh) by (apply Rmult_le_compat; lra).
  assert (Z : 0 <= q * gl) by (apply Rmult_le_pos; lra).
  assert (Dlo : 0 < p + q * gl) by lra.
  assert (D : 0 < p' + q' * G) by lra.
  assert (Dhi : 0 < p'' + q'' * gh) by lra.
  assert (Hv : vo = E * / (p' + q' * G)).
  { rewrite <- H. field. apply Rgt_not_eq. lra. }
  assert (I1 : / (p'' + q'' * gh) <= / (p' + q' * G)).
  { apply Rinv_le_contravar; lra. }
  assert (I2 : / (p' + q' * G) <= / (p + q * gl)).
  { apply Rinv_le_contravar; lra. }
  assert (N1 : 0 <= / (p'' + q'' * gh)).
  { apply Rlt_le. apply Rinv_0_lt_compat. exact Dhi. }
  assert (N2 : 0 <= / (p' + q' * G)).
  { apply Rlt_le. apply Rinv_0_lt_compat. exact D. }
  rewrite Hv. split; apply Rmult_le_compat; lra.
Qed.

(* 5. error growth with the number of stages *)
Definition scale (k : R) (s : stage) :=
  match s with Ser r => Ser (k * r) | Sh g => Sh (k * g) end.
Definition msc (k : R) (X : twoport_v1.mat R) :=
  let (p, q, u, v) := X in mk (k * p) (k * q) (k * u) (k * v).

Lemma chain_good : forall l, Forall nonneg l -> good (chain l).
Proof.
  induction l as [| s t IH]; intro H.
  - cbn [chain]. cbv beta iota delta [good]. repeat split; lra.
  - pose proof (Forall_inv H) as Hs.
    pose proof (Forall_inv_tail H) as Ht.
    specialize (IH Ht). cbn [chain]. revert IH.
    destruct (chain t) as [p q u v]. intro IH.
    cbv beta iota delta [good] in IH. destruct IH as (G1 & G2 & G3 & G4).
    destruct s as [r | g]; cbv beta iota delta [nonneg val] in Hs.
    + rewrite ser_step. cbv beta iota delta [good].
      assert (Z1 : 0 <= r * u) by (apply Rmult_le_pos; lra).
      assert (Z2 : 0 <= r * v) by (apply Rmult_le_pos; lra).
      repeat split; lra.
    + rewrite sh_step. cbv beta iota delta [good].
      assert (Z1 : 0 <= g * p) by (apply Rmult_le_pos; lra).
      assert (Z2 : 0 <= g * q) by (apply Rmult_le_pos; lra).
      repeat split; lra.
Qed.

Theorem chain_scale_up : forall k l, 1 <= k -> Forall nonneg l ->
  mle (chain (map (scale k) l)) (msc (k ^ length l) (chain l)).
Proof.
  intros k l Hk. induction l as [| s t IH]; intro H.
  - cbn [map chain length pow]. cbv beta iota delta [mle msc].
    repeat split; lra.
  - pose proof (Forall_inv H) as Hs.
    pose proof (Forall_inv_tail H) as Ht.
    specialize (IH Ht). pose proof (chain_good t Ht) as G.
    assert (K1 : 1 <= k ^ length t) by (apply pow_R1_Rle; exact Hk).
    cbn [map chain length pow]. set (K := k ^ length t) in *.
    revert IH G.
    destruct (chain (map (scale k) t)) as [p' q' u' v'].
    destruct (chain t) as [p q u v].
    intros IH G.
    cbv beta iota delta [mle msc] in IH. cbv beta iota delta [good] in G.
    destruct IH as (M1 & M2 & M3 & M4). destruct G as (G1 & G2 & G3 & G4).
    assert (KK : K <= k * K).
    { rewrite <- (Rmult_1_l K) at 1. apply Rmult_le_compat_r; lra. }
    assert (P1 : K * p <= (k * K) * p) by (apply Rmult_le_compat_r; lra).
    assert (P2 : K * q <= (k * K) * q) by (apply Rmult_le_compat_r; lra).
    assert (P3 : K * u <= (k * K) * u) by (apply Rmult_le_compat_r; lra).
    assert (P4 : K * v <= (k * K) * v) by (apply Rmult_le_compat_r; lra).
    destruct s as [r | g]; cbv beta iota delta [nonneg val] in Hs;
      cbv beta iota delta [scale].
    + assert (N : 0 <= k * r) by (apply Rmult_le_pos; lra).
      assert (Q1 : (k * r) * u' <= (k * r) * (K * u))
        by (apply Rmult_le_compat_l; lra).
      assert (Q2 : (k * r) * v' <= (k * r) * (K * v))
        by (apply Rmult_le_compat_l; lra).
      rewrite !ser_step. cbv beta iota delta [mle msc].
      replace ((k * K) * (p + r * u))
        with ((k * K) * p + (k * r) * (K * u)) by ring.
      replace ((k * K) * (q + r * v))
        with ((k * K) * q + (k * r) * (K * v)) by ring.
      repeat split; lra.
    + assert (N : 0 <= k * g) by (apply Rmult_le_pos; lra).
      assert (Q1 : (k * g) * p' <= (k * g) * (K * p))
        by (apply Rmult_le_compat_l; lra).
      assert (Q2 : (k * g) * q' <= (k * g) * (K * q))
        by (apply Rmult_le_compat_l; lra).
      rewrite !sh_step. cbv beta iota delta [mle msc].
      replace ((k * K) * (g * p + u))
        with ((k * g) * (K * p) + (k * K) * u) by ring.
      replace ((k * K) * (g * q + v))
        with ((k * g) * (K * q) + (k * K) * v) by ring.
      repeat split; lra.
Qed.

Theorem chain_scale_down : forall k l, 0 <= k <= 1 -> Forall nonneg l ->
  mle (msc (k ^ length l) (chain l)) (chain (map (scale k) l)).
Proof.
  intros k l [Hk0 Hk1]. induction l as [| s t IH]; intro H.
  - cbn [map chain length pow]. cbv beta iota delta [mle msc].
    repeat split; lra.
  - pose proof (Forall_inv H) as Hs.
    pose proof (Forall_inv_tail H) as Ht.
    specialize (IH Ht). pose proof (chain_good t Ht) as G.
    assert (K0 : 0 <= k ^ length t) by (apply pow_le; exact Hk0).
    cbn [map chain length pow]. set (K := k ^ length t) in *.
    revert IH G.
    destruct (chain (map (scale k) t)) as [p' q' u' v'].
    destruct (chain t) as [p q u v].
    intros IH G.
    cbv beta iota delta [mle msc] in IH. cbv beta iota delta [good] in G.
    destruct IH as (M1 & M2 & M3 & M4). destruct G as (G1 & G2 & G3 & G4).
    assert (KK : k * K <= K).
    { rewrite <- (Rmult_1_l K) at 2. apply Rmult_le_compat_r; lra. }
    assert (P1 : (k * K) * p <= K * p) by (apply Rmult_le_compat_r; lra).
    assert (P2 : (k * K) * q <= K * q) by (apply Rmult_le_compat_r; lra).
    assert (P3 : (k * K) * u <= K * u) by (apply Rmult_le_compat_r; lra).
    assert (P4 : (k * K) * v <= K * v) by (apply Rmult_le_compat_r; lra).
    destruct s as [r | g]; cbv beta iota delta [nonneg val] in Hs;
      cbv beta iota delta [scale].
    + assert (N : 0 <= k * r) by (apply Rmult_le_pos; lra).
      assert (Q1 : (k * r) * (K * u) <= (k * r) * u')
        by (apply Rmult_le_compat_l; lra).
      assert (Q2 : (k * r) * (K * v) <= (k * r) * v')
        by (apply Rmult_le_compat_l; lra).
      rewrite !ser_step. cbv beta iota delta [mle msc].
      replace ((k * K) * (p + r * u))
        with ((k * K) * p + (k * r) * (K * u)) by ring.
      replace ((k * K) * (q + r * v))
        with ((k * K) * q + (k * r) * (K * v)) by ring.
      repeat split; lra.
    + assert (N : 0 <= k * g) by (apply Rmult_le_pos; lra).
      assert (Q1 : (k * g) * (K * p) <= (k * g) * p')
        by (apply Rmult_le_compat_l; lra).
      assert (Q2 : (k * g) * (K * q) <= (k * g) * q')
        by (apply Rmult_le_compat_l; lra).
      rewrite !sh_step. cbv beta iota delta [mle msc].
      replace ((k * K) * (g * p + u))
        with ((k * g) * (K * p) + (k * K) * u) by ring.
      replace ((k * K) * (g * q + v))
        with ((k * g) * (K * q) + (k * K) * v) by ring.
      repeat split; lra.
Qed.

(* 6. link to finite normalization: H001 (p_i = w_i / Z, Z kept),
      guard H005 (Z > 0 required before division) *)
Fixpoint total (l : list R) : R :=
  match l with [] => 0 | x :: t => x + total t end.
Definition shares (Z : R) (l : list R) := map (fun r => r * / Z) l.

Lemma total_scale : forall k l, total (map (fun r => r * k) l) = total l * k.
Proof.
  intros k l. induction l as [| x t IH]; cbn [map total].
  - ring.
  - rewrite IH. ring.
Qed.

Theorem shares_sum : forall Z l, total l = Z -> 0 < Z -> total (shares Z l) = 1.
Proof.
  intros Z l H HZ. unfold shares. rewrite total_scale. rewrite H.
  apply Rinv_r. apply Rgt_not_eq. lra.
Qed.

Theorem shares_inverse : forall Z l, Z <> 0 ->
  map (fun p => p * Z) (shares Z l) = l.
Proof.
  intros Z l HZ. unfold shares. induction l as [| x t IH]; cbn [map].
  - reflexivity.
  - rewrite IH. f_equal. field. exact HZ.
Qed.

Theorem series_chain : forall l, chain (map Ser l) = mk 1 (total l) 0 1.
Proof.
  induction l as [| x t IH]; cbn [map chain total].
  - reflexivity.
  - rewrite IH. rewrite ser_step. f_equal; ring.
Qed.

Theorem parallel_chain : forall l, chain (map Sh l) = mk 1 0 (total l) 1.
Proof.
  induction l as [| x t IH]; cbn [map chain total].
  - reflexivity.
  - rewrite IH. rewrite sh_step. f_equal; ring.
Qed.

(* every series voltage drop is E times its normalized share *)
Theorem divider_is_normalization : forall E Cur Z l,
  0 < Z -> total l = Z -> Cur * Z = E ->
  map (fun r => Cur * r) l = map (fun p => E * p) (shares Z l).
Proof.
  intros E Cur Z l HZ _ H. unfold shares.
  induction l as [| x t IH]; cbn [map].
  - reflexivity.
  - rewrite IH. f_equal. rewrite <- H. field. apply Rgt_not_eq. lra.
Qed.

Theorem drops_sum : forall E Z l,
  0 < Z -> total l = Z -> total (map (fun p => E * p) (shares Z l)) = E.
Proof.
  intros E Z l HZ H.
  assert (A : forall m, total (map (fun p => E * p) m) = E * total m).
  { induction m as [| x t IH]; cbn [map total].
    - ring.
    - rewrite IH. ring. }
  rewrite A. rewrite (shares_sum Z l H HZ). ring.
Qed.

(* 7. boundary: with mixed signs, end points do not bound the magnitude *)
Theorem endpoints_not_enough :
  exists c, 1/2 <= c <= 3/2 /\
    (1 - c) * (1 - c) < (1 - 1/2) * (1 - 1/2) /\
    (1 - c) * (1 - c) < (1 - 3/2) * (1 - 3/2).
Proof. exists 1. repeat split; lra. Qed.

(* 8. AUDREC-037: reversing both flow reference directions *)
Section Flip.
Variable K : Type.
Variables (k0 k1 : K) (add mu sub : K -> K -> K) (opp : K -> K)
          (div : K -> K -> K) (inv : K -> K).
Hypothesis Kf : field_theory k0 k1 add mu sub opp div inv (@eq K).
Add Field KF3 : Kf.

Definition sgn := twoport_v1.M K k1 k0 k0 (opp k1).
Definition flip (X : twoport_v1.mat K) :=
  let (p, q, u, v) := X in twoport_v1.M K p (opp q) (opp u) v.
Definition vflip (x : twoport_v1.vec K) :=
  let (y, z) := x in twoport_v1.V K y (opp z).

Theorem flip_is_sim : forall X,
  twoport_v1.mm K add mu (twoport_v1.mm K add mu sgn X) sgn = flip X.
Proof.
  intros [p q u v].
  cbv beta iota delta [sgn flip twoport_v1.mm twoport_v1.m11 twoport_v1.m12
                       twoport_v1.m21 twoport_v1.m22].
  f_equal; ring.
Qed.

Theorem flip_involutive : forall X, flip (flip X) = X.
Proof.
  intros [p q u v]. cbv beta iota delta [flip]. f_equal; ring.
Qed.

Theorem flip_compose : forall X Y,
  flip (twoport_v1.mm K add mu X Y)
  = twoport_v1.mm K add mu (flip X) (flip Y).
Proof.
  intros [p q u v] [e f g h].
  cbv beta iota delta [flip twoport_v1.mm twoport_v1.m11 twoport_v1.m12
                       twoport_v1.m21 twoport_v1.m22].
  f_equal; ring.
Qed.

Theorem flip_state : forall T x y,
  x = twoport_v1.mv K add mu T y ->
  vflip x = twoport_v1.mv K add mu (flip T) (vflip y).
Proof.
  intros [p q u v] x [y z] H. subst x.
  cbv beta iota delta [flip vflip twoport_v1.mv twoport_v1.m11 twoport_v1.m12
                       twoport_v1.m21 twoport_v1.m22 twoport_v1.v1
                       twoport_v1.v2].
  f_equal; ring.
Qed.

End Flip.

Print Assumptions chain_mono.
Print Assumptions chain_enclosure.
Print Assumptions det_chain.
Print Assumptions ladder_output_bounds.
Print Assumptions chain_scale_up.
Print Assumptions chain_scale_down.
Print Assumptions shares_sum.
Print Assumptions shares_inverse.
Print Assumptions series_chain.
Print Assumptions parallel_chain.
Print Assumptions divider_is_normalization.
Print Assumptions drops_sum.
Print Assumptions endpoints_not_enough.
Print Assumptions flip_is_sim.
Print Assumptions flip_involutive.
Print Assumptions flip_compose.
Print Assumptions flip_state.
