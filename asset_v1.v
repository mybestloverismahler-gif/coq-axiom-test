(* asset_v1.v 2026-12-29 : the ladder circuit as a reusable operator.
   Any number of stages, each with its own series impedance zr + i zi and
   shunt admittance yr + i yi.  State = complex voltage and current.
   Math only: the node laws are modelling assumptions, not proved here. *)
Require Import Reals Lra List Field.
Require ladder_v1.
Require rc3_v1.
Import ListNotations.
Local Open Scope R_scope.

Record st := S4 { vr : R; vi : R; ir : R; ii : R }.
Record stg := Stg { zr : R; zi : R; yr : R; yi : R }.

Definition shunt (g h : R) (x : st) :=
  let (a, b, c, d) := x in
  S4 a b (c + (g * a - h * b)) (d + (g * b + h * a)).
Definition series (r q : R) (x : st) :=
  let (a, b, c, d) := x in
  S4 (a + (r * c - q * d)) (b + (r * d + q * c)) c d.
Definition step (s : stg) (x : st) :=
  let (r, q, g, h) := s in series r q (shunt g h x).
Fixpoint run (l : list stg) (y : st) : st :=
  match l with [] => y | s :: t => step s (run t y) end.

(* A1. node laws of the whole ladder, stage by stage *)
Inductive laws : list stg -> st -> st -> Prop :=
  | laws_nil : forall x, laws [] x x
  | laws_cons : forall s t x m y,
      laws t m y ->
      vr x - vr m = zr s * ir x - zi s * ii x ->
      vi x - vi m = zr s * ii x + zi s * ir x ->
      ir x - ir m = yr s * vr m - yi s * vi m ->
      ii x - ii m = yr s * vi m + yi s * vr m ->
      laws (s :: t) x y.

Theorem laws_iff_run : forall l x y, laws l x y <-> x = run l y.
Proof.
  intros l x y. split.
  - intro H. induction H as [x | s t x m y Ht IH E1 E2 E3 E4].
    + reflexivity.
    + cbn [run]. rewrite <- IH.
      destruct x as [a b c d]. destruct m as [a0 b0 c0 d0].
      destruct s as [r q g h].
      cbn [vr vi ir ii zr zi yr yi] in *.
      cbv beta iota delta [step series shunt].
      assert (Hc : c = c0 + (g * a0 - h * b0)) by lra.
      assert (Hd : d = d0 + (g * b0 + h * a0)) by lra.
      subst c. subst d.
      assert (Ha : a = a0 + (r * (c0 + (g * a0 - h * b0))
                             - q * (d0 + (g * b0 + h * a0)))) by lra.
      assert (Hb : b = b0 + (r * (d0 + (g * b0 + h * a0))
                             + q * (c0 + (g * a0 - h * b0)))) by lra.
      subst a. subst b. reflexivity.
  - intro H. subst x. revert y.
    induction l as [| s t IH]; intro y; cbn [run].
    + apply laws_nil.
    + apply laws_cons with (m := run t y);
        [ apply IH | | | | ];
        destruct (run t y) as [a b c d]; destruct s as [r q g h];
        cbv beta iota delta [step series shunt vr vi ir ii zr zi yr yi];
        ring.
Qed.

(* A2. a sub-ladder can be used as a black box, and expanded again *)
Theorem run_app : forall l1 l2 y, run (l1 ++ l2) y = run l1 (run l2 y).
Proof.
  intros l1 l2 y. induction l1 as [| s t IH]; cbn [app run].
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

(* A3. the way back *)
Definition unstep (s : stg) (x : st) :=
  let (r, q, g, h) := s in shunt (- g) (- h) (series (- r) (- q) x).
Fixpoint back (l : list stg) (x : st) : st :=
  match l with [] => x | s :: t => back t (unstep s x) end.

Lemma unstep_step : forall s x, unstep s (step s x) = x.
Proof.
  intros [r q g h] [a b c d].
  cbv beta iota delta [unstep step series shunt].
  f_equal; ring.
Qed.

Theorem back_run : forall l y, back l (run l y) = y.
Proof.
  intros l y. induction l as [| s t IH]; cbn [run back].
  - reflexivity.
  - rewrite unstep_step. exact IH.
Qed.

(* A4. complex linearity: one transfer number describes the open ladder *)
Definition cmul (p q : R) (x : st) :=
  let (a, b, c, d) := x in
  S4 (p * a - q * b) (p * b + q * a) (p * c - q * d) (p * d + q * c).
Definition open_end := S4 1 0 0 0.

Lemma step_cmul : forall s p q x, step s (cmul p q x) = cmul p q (step s x).
Proof.
  intros [r w g h] p q [a b c d].
  cbv beta iota delta [step series shunt cmul].
  f_equal; ring.
Qed.

Lemma run_cmul : forall l p q y, run l (cmul p q y) = cmul p q (run l y).
Proof.
  intros l p q y. induction l as [| s t IH]; cbn [run].
  - reflexivity.
  - rewrite IH. apply step_cmul.
Qed.

Theorem input_from_output : forall l p q,
  run l (S4 p q 0 0) = cmul p q (run l open_end).
Proof.
  intros l p q. rewrite <- run_cmul. f_equal.
  cbv beta iota delta [cmul open_end]. f_equal; ring.
Qed.

(* A5. passivity: parts with non-negative real part never create power *)
Definition mag (x : st) := vr x * vr x + vi x * vi x.
Definition cur (x : st) := ir x * ir x + ii x * ii x.
Definition power (x : st) := vr x * ir x + vi x * ii x.
Definition passive (s : stg) := 0 <= zr s /\ 0 <= yr s.
Definition resistive (s : stg) := passive s /\ zi s = 0.

Lemma shunt_power : forall g h x,
  power (shunt g h x) = power x + g * mag x.
Proof.
  intros g h [a b c d].
  cbv beta iota delta [power mag shunt vr vi ir ii]. ring.
Qed.
Lemma series_power : forall r q x,
  power (series r q x) = power x + r * cur x.
Proof.
  intros r q [a b c d].
  cbv beta iota delta [power cur series vr vi ir ii]. ring.
Qed.
Lemma shunt_mag : forall g h x, mag (shunt g h x) = mag x.
Proof. intros g h [a b c d]. reflexivity. Qed.
Lemma series_mag : forall r x,
  mag (series r 0 x) = mag x + 2 * r * power x + r * r * cur x.
Proof.
  intros r [a b c d].
  cbv beta iota delta [mag power cur series vr vi ir ii]. ring.
Qed.
Lemma mag_nonneg : forall x, 0 <= mag x.
Proof.
  intro x. unfold mag.
  pose proof (Rle_0_sqr (vr x)) as A. pose proof (Rle_0_sqr (vi x)) as B.
  unfold Rsqr in *. lra.
Qed.
Lemma cur_nonneg : forall x, 0 <= cur x.
Proof.
  intro x. unfold cur.
  pose proof (Rle_0_sqr (ir x)) as A. pose proof (Rle_0_sqr (ii x)) as B.
  unfold Rsqr in *. lra.
Qed.

Theorem run_passive : forall l y,
  Forall passive l -> 0 <= power y -> 0 <= power (run l y).
Proof.
  intros l y. induction l as [| s t IH]; intros H Hy; cbn [run].
  - exact Hy.
  - pose proof (Forall_inv H) as Hs.
    pose proof (Forall_inv_tail H) as Ht.
    specialize (IH Ht Hy).
    destruct s as [r q g h]. unfold passive in Hs. cbn [zr yr] in Hs.
    destruct Hs as [Hr Hg]. cbv beta iota delta [step].
    rewrite series_power. rewrite shunt_power.
    assert (A : 0 <= g * mag (run t y))
      by (apply Rmult_le_pos; [ exact Hg | apply mag_nonneg ]).
    assert (B : 0 <= r * cur (shunt g h (run t y)))
      by (apply Rmult_le_pos; [ exact Hr | apply cur_nonneg ]).
    lra.
Qed.

(* A6. resistive series parts: the voltage never grows towards the output *)
Theorem run_mag : forall l y,
  Forall resistive l -> 0 <= power y ->
  mag y <= mag (run l y) /\ 0 <= power (run l y).
Proof.
  intros l y. induction l as [| s t IH]; intros H Hy; cbn [run].
  - split; [ lra | exact Hy ].
  - pose proof (Forall_inv H) as Hs.
    pose proof (Forall_inv_tail H) as Ht.
    destruct (IH Ht Hy) as [M P].
    destruct s as [r q g h]. unfold resistive, passive in Hs.
    cbn [zr zi yr] in Hs. destruct Hs as [[Hr Hg] Hq]. subst q.
    cbv beta iota delta [step].
    rewrite series_mag. rewrite series_power.
    rewrite shunt_mag. rewrite shunt_power.
    assert (A : 0 <= g * mag (run t y))
      by (apply Rmult_le_pos; [ exact Hg | apply mag_nonneg ]).
    assert (B : 0 <= r * cur (shunt g h (run t y)))
      by (apply Rmult_le_pos; [ exact Hr | apply cur_nonneg ]).
    assert (C : 0 <= 2 * r * (power (run t y) + g * mag (run t y)))
      by (apply Rmult_le_pos; lra).
    assert (D : 0 <= r * r * cur (shunt g h (run t y))).
    { apply Rmult_le_pos; [ apply Rmult_le_pos; exact Hr
                          | apply cur_nonneg ]. }
    split; lra.
Qed.

(* A7. hence the transfer number never vanishes *)
Theorem transfer_nonzero : forall l,
  Forall resistive l -> 1 <= mag (run l open_end).
Proof.
  intros l H.
  assert (P : power open_end = 0)
    by (cbv beta iota delta [power open_end vr vi ir ii]; ring).
  assert (M : mag open_end = 1)
    by (cbv beta iota delta [mag open_end vr vi]; ring).
  assert (Q : 0 <= power open_end) by lra.
  destruct (run_mag l open_end H Q) as [A _]. lra.
Qed.

(* A8. for every input there is exactly one open-end output *)
Theorem output_exists : forall l U W, Forall resistive l ->
  exists p q, vr (run l (S4 p q 0 0)) = U /\ vi (run l (S4 p q 0 0)) = W.
Proof.
  intros l U W H. pose proof (transfer_nonzero l H) as N.
  remember (run l open_end) as D eqn:E. destruct D as [a b c d].
  unfold mag in N. cbn [vr vi] in N.
  exists ((U * a + W * b) / (a * a + b * b)),
         ((W * a - U * b) / (a * a + b * b)).
  rewrite input_from_output. rewrite <- E.
  cbv beta iota delta [cmul vr vi].
  split; field; apply Rgt_not_eq; lra.
Qed.

Theorem output_unique : forall l p q U W, Forall resistive l ->
  vr (run l (S4 p q 0 0)) = U -> vi (run l (S4 p q 0 0)) = W ->
  let D := run l open_end in
  p = (U * vr D + W * vi D) / mag D /\ q = (W * vr D - U * vi D) / mag D.
Proof.
  intros l p q U W H HU HW D. unfold D.
  pose proof (transfer_nonzero l H) as N.
  rewrite input_from_output in HU. rewrite input_from_output in HW.
  destruct (run l open_end) as [a b c d].
  unfold mag in *. cbv beta iota delta [cmul vr vi] in *.
  subst U. subst W.
  split; field; apply Rgt_not_eq; lra.
Qed.

(* A9. gain at most one, any length, any frequency, unequal parts *)
Theorem gain_le_one : forall l p q, Forall resistive l ->
  p * p + q * q <= mag (run l (S4 p q 0 0)).
Proof.
  intros l p q H.
  assert (Q : 0 <= power (S4 p q 0 0))
    by (cbv beta iota delta [power vr vi ir ii]; lra).
  destruct (run_mag l (S4 p q 0 0) H Q) as [A _].
  unfold mag at 1 in A. cbn [vr vi] in A. exact A.
Qed.

(* A10. boundary: with reactive series parts the voltage can grow *)
Theorem reactive_series_can_amplify :
  exists s, passive s /\ mag (step s open_end) < mag open_end.
Proof.
  exists (Stg 0 1 0 (1/2)). split.
  - unfold passive. cbn [zr yr]. lra.
  - cbv beta iota delta [mag step series shunt open_end vr vi]. lra.
Qed.

(* B1. instance: the three-stage RC circuit, and its link to rc3_v1 *)
Definition rc3 (y : R) := [Stg 1 0 0 y; Stg 1 0 0 y; Stg 1 0 0 y].

Theorem rc3_gain : forall y, mag (run (rc3 y) open_end) = rc3_v1.Q3 y.
Proof.
  intro y. unfold rc3_v1.Q3, rc3_v1.Q3u.
  cbv beta iota delta [mag rc3 run step series shunt open_end vr vi].
  ring.
Qed.

Theorem rc3_range : forall w Ra r Rb Ka c Kb,
  0 <= w -> 0 <= Ra -> Ra <= r <= Rb -> 0 <= Ka -> Ka <= c <= Kb ->
  / mag (run (rc3 (w * Rb * Kb)) open_end)
    <= / mag (run (rc3 (w * r * c)) open_end)
    <= / mag (run (rc3 (w * Ra * Ka)) open_end).
Proof.
  intros w Ra r Rb Ka c Kb Hw HR Hr HK Hc.
  rewrite !rc3_gain. apply rc3_v1.gain_bounds; assumption.
Qed.

Theorem rc3_identify : forall a b, 0 <= a -> 0 <= b ->
  mag (run (rc3 a) open_end) = mag (run (rc3 b) open_end) -> a = b.
Proof.
  intros a b Ha Hb E. rewrite !rc3_gain in E.
  apply rc3_v1.gain_identifies; assumption.
Qed.

(* B2. instance: DC resistor ladder, and its link to ladder_v1 *)
Definition dc (rg : R * R) := let (r, g) := rg in Stg r 0 g 0.
Fixpoint expand (l : list (R * R)) : list ladder_v1.stage :=
  match l with
  | [] => []
  | (r, g) :: t => ladder_v1.Ser r :: ladder_v1.Sh g :: expand t
  end.
Definition c21 (X : twoport_v1.mat R) := let (_, _, u, _) := X in u.

Theorem dc_is_ladder : forall l e,
  run (map dc l) (S4 e 0 0 0)
  = S4 (ladder_v1.a11 (ladder_v1.chain (expand l)) * e) 0
       (c21 (ladder_v1.chain (expand l)) * e) 0.
Proof.
  intros l e. induction l as [| [r g] t IH].
  - cbn [map run expand ladder_v1.chain].
    cbv beta iota delta [ladder_v1.a11 c21]. f_equal; ring.
  - cbn [map run expand ladder_v1.chain]. rewrite IH.
    destruct (ladder_v1.chain (expand t)) as [p q u v].
    rewrite ladder_v1.sh_step. rewrite ladder_v1.ser_step.
    cbv beta iota delta [dc step series shunt ladder_v1.a11 c21].
    f_equal; ring.
Qed.

Print Assumptions laws_iff_run.
Print Assumptions run_app.
Print Assumptions back_run.
Print Assumptions input_from_output.
Print Assumptions run_passive.
Print Assumptions run_mag.
Print Assumptions transfer_nonzero.
Print Assumptions output_exists.
Print Assumptions output_unique.
Print Assumptions gain_le_one.
Print Assumptions reactive_series_can_amplify.
Print Assumptions rc3_gain.
Print Assumptions rc3_range.
Print Assumptions rc3_identify.
Print Assumptions dc_is_ladder.
