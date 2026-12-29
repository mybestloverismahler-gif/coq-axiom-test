(* multi_v1.v 2026-12-29 : closed delay-line circuit (ideal source, n sections,
   fixed load Z0) and its distance from a pure delay for a finite sum of tones.
   Math only; steady state per tone and superposition are modelling assumptions. *)
Require Import Reals Lra List.
Require Import asset_v1.
Require Import line_v1.
Import ListNotations.
Local Open Scope R_scope.

Definition den (th c : R) :=
  cos th * cos th + (c * sin th) * (c * sin th).
Definition out_re (th c p q : R) := (p * cos th + q * (c * sin th)) / den th c.
Definition out_im (th c p q : R) := (q * cos th - p * (c * sin th)) / den th c.
Definition load (Z0 a b : R) := S4 a b (a / Z0) (b / Z0).

Lemma cs1 : forall x, cos x * cos x + sin x * sin x = 1.
Proof. intro x. pose proof (sin2_cos2 x) as P. unfold Rsqr in P. lra. Qed.

Lemma den_low : forall u v c, u * u + v * v = 1 -> 0 < c <= 1 ->
  c * c <= u * u + (c * v) * (c * v).
Proof.
  intros u v c H Hc.
  assert (C1 : c * c <= 1 * 1) by (apply Rmult_le_compat; lra).
  assert (K : 0 <= (u * u) * (1 - c * c)).
  { apply Rmult_le_pos; [apply Rle_0_sqr | lra]. }
  assert (E : u * u + (c * v) * (c * v) - c * c
              = (u * u) * (1 - c * c) + c * c * (u * u + v * v - 1)) by ring.
  rewrite H in E. lra.
Qed.

Lemma den_pos : forall th c, 0 < c <= 1 -> 0 < den th c.
Proof.
  intros th c H. apply Rlt_le_trans with (c * c).
  - apply Rmult_lt_0_compat; lra.
  - unfold den. apply den_low; [apply cs1 | assumption].
Qed.

(* C1. the closed circuit: the load voltage produced by input voltage p + iq *)
Lemma out_back : forall th c p q, 0 < c <= 1 ->
  cos th * out_re th c p q - c * sin th * out_im th c p q = p /\
  cos th * out_im th c p q + c * sin th * out_re th c p q = q.
Proof.
  intros th c p q H.
  assert (D : den th c <> 0) by (pose proof (den_pos th c H); lra).
  unfold out_re, out_im, den in *. split; field; first [ assumption | intro Z; apply D; lra ].
Qed.

Theorem closed_solves : forall n h Z0 p q, Z0 <> 0 -> 0 < cos h ->
  let x := run (cells n h Z0)
             (load Z0 (out_re (2 * INR n * h) (cos h) p q)
                      (out_im (2 * INR n * h) (cos h) p q)) in
  vr x = p /\ vi x = q.
Proof.
  intros n h Z0 p q HZ Hc x.
  assert (Hc1 : 0 < cos h <= 1)
    by (destruct (COS_bound h); split; lra).
  assert (Hc0 : cos h <> 0) by lra.
  destruct (out_back (2 * INR n * h) (cos h) p q Hc1) as [E1 E2].
  unfold x. rewrite cells_line by assumption.
  unfold line, load. cbn [vr vi]. split.
  - transitivity
      (cos (2 * INR n * h) * out_re (2 * INR n * h) (cos h) p q
       - cos h * sin (2 * INR n * h) * out_im (2 * INR n * h) (cos h) p q).
    + field; assumption.
    + exact E1.
  - transitivity
      (cos (2 * INR n * h) * out_im (2 * INR n * h) (cos h) p q
       + cos h * sin (2 * INR n * h) * out_re (2 * INR n * h) (cos h) p q).
    + field; assumption.
    + exact E2.
Qed.

(* C2. amplitude and phase helpers *)
Lemma amp : forall x y a,
  Rabs (x * cos a - y * sin a) <= sqrt (x * x + y * y).
Proof.
  intros x y a. rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr.
  assert (E : x * x + y * y - (x * cos a - y * sin a) * (x * cos a - y * sin a)
              = (x * sin a + y * cos a) * (x * sin a + y * cos a)
                + (x * x + y * y) * (1 - (cos a * cos a + sin a * sin a)))
    by ring.
  rewrite cs1 in E.
  pose proof (Rle_0_sqr (x * sin a + y * cos a)) as K. unfold Rsqr in K. lra.
Qed.

Lemma sin_above : forall d, 0 <= d -> - d <= sin d.
Proof.
  intros d [H0 | H0].
  - destruct (MVT_cor2 (fun x => x + sin x) (fun x => 1 + cos x) 0 d H0)
      as [c [E _]].
    + intros c _. cbv beta. apply (derivable_pt_lim_plus id sin).
      * apply derivable_pt_lim_id.
      * apply derivable_pt_lim_sin.
    + cbv beta in E. rewrite sin_0 in E.
      pose proof (COS_bound c) as B.
      assert (0 <= (1 + cos c) * d) by (apply Rmult_le_pos; lra).
      lra.
  - subst d. rewrite sin_0. lra.
Qed.

Lemma sin_abs : forall d, Rabs (sin d) <= Rabs d.
Proof.
  intro d. destruct (Rle_dec 0 d) as [H | H].
  - rewrite (Rabs_right d) by lra. apply Rabs_le.
    split; [apply sin_above | apply sin_below]; assumption.
  - assert (H1 : 0 <= - d) by lra.
    rewrite <- (Rabs_Ropp d). rewrite (Rabs_right (- d)) by lra.
    rewrite <- (Rabs_Ropp (sin d)). rewrite <- sin_neg.
    apply Rabs_le.
    split; [apply sin_above | apply sin_below]; assumption.
Qed.

Lemma phase_shift : forall p q f1 f2,
  Rabs ((p * cos f1 - q * sin f1) - (p * cos f2 - q * sin f2))
  <= sqrt (p * p + q * q) * Rabs (f1 - f2).
Proof.
  intros p q f1 f2.
  assert (X : exists m d, f1 = m + d /\ f2 = m - d).
  { exists ((f1 + f2) / 2), ((f1 - f2) / 2). split; field. }
  destruct X as (m & d & E1 & E2). rewrite E1, E2.
  replace (m + d - (m - d)) with (2 * d) by ring.
  replace ((p * cos (m + d) - q * sin (m + d))
           - (p * cos (m - d) - q * sin (m - d)))
    with (-2 * sin d * (p * sin m + q * cos m))
    by (rewrite cos_plus, cos_minus, sin_plus, sin_minus; ring).
  rewrite !Rabs_mult.
  replace (Rabs (-2)) with 2 by (rewrite Rabs_left by lra; ring).
  rewrite (Rabs_right 2) by lra.
  assert (K : Rabs (p * sin m + q * cos m) <= sqrt (p * p + q * q)).
  { pose proof (amp q (- p) m) as K.
    replace (q * cos m - - p * sin m) with (p * sin m + q * cos m) in K by ring.
    replace (q * q + - p * - p) with (p * p + q * q) in K by ring.
    exact K. }
  replace (sqrt (p * p + q * q) * (2 * Rabs d))
    with (2 * Rabs d * sqrt (p * p + q * q)) by ring.
  pose proof (sin_abs d) as A. pose proof (Rabs_pos (sin d)) as B.
  apply Rmult_le_compat; [lra | apply Rabs_pos | lra | exact K].
Qed.

(* C3. the circuit against a pure rotation, as algebra *)
Lemma key : forall u v c a b e,
  u * u + v * v = 1 -> 0 < c <= 1 -> 0 <= e -> 1 <= (1 + e) * c ->
  (a - (u * (u * a - c * v * b) + v * (u * b + c * v * a)))
  * (a - (u * (u * a - c * v * b) + v * (u * b + c * v * a)))
  + (b - (- v * (u * a - c * v * b) + u * (u * b + c * v * a)))
    * (b - (- v * (u * a - c * v * b) + u * (u * b + c * v * a)))
  <= e * e * ((u * a - c * v * b) * (u * a - c * v * b)
              + (u * b + c * v * a) * (u * b + c * v * a)).
Proof.
  intros u v c a b e H Hc He Hec.
  assert (E1 : a - (u * (u * a - c * v * b) + v * (u * b + c * v * a))
               = (1 - c) * v * (v * a - u * b)).
  { transitivity (a * (u * u + v * v)
      - (u * (u * a - c * v * b) + v * (u * b + c * v * a))).
    - rewrite H. ring.
    - ring. }
  assert (E2 : b - (- v * (u * a - c * v * b) + u * (u * b + c * v * a))
               = (1 - c) * v * (v * b + u * a)).
  { transitivity (b * (u * u + v * v)
      - (- v * (u * a - c * v * b) + u * (u * b + c * v * a))).
    - rewrite H. ring.
    - ring. }
  rewrite E1, E2.
  assert (E3 : (1 - c) * v * (v * a - u * b) * ((1 - c) * v * (v * a - u * b))
             + (1 - c) * v * (v * b + u * a) * ((1 - c) * v * (v * b + u * a))
             = (1 - c) * (1 - c) * (v * v) * (a * a + b * b)).
  { transitivity ((1 - c) * (1 - c) * (v * v)
                  * ((a * a + b * b) * (u * u + v * v))).
    - ring.
    - rewrite H. ring. }
  assert (E4 : (u * a - c * v * b) * (u * a - c * v * b)
             + (u * b + c * v * a) * (u * b + c * v * a)
             = (u * u + (c * v) * (c * v)) * (a * a + b * b)) by ring.
  rewrite E3, E4.
  assert (N : 0 <= a * a + b * b)
    by (apply Rplus_le_le_0_compat; apply Rle_0_sqr).
  assert (A0 : (1 - c) * (1 - c) <= (e * c) * (e * c))
    by (apply Rmult_le_compat; lra).
  assert (S1 : v * v <= 1).
  { pose proof (Rle_0_sqr u) as K. unfold Rsqr in K. lra. }
  assert (A : (1 - c) * (1 - c) * (v * v) <= (e * c) * (e * c) * 1).
  { apply Rmult_le_compat;
      [apply Rle_0_sqr | apply Rle_0_sqr | exact A0 | exact S1]. }
  pose proof (den_low u v c H Hc) as B.
  apply Rle_trans with ((e * c) * (e * c) * 1 * (a * a + b * b)).
  - apply Rmult_le_compat_r; [exact N | exact A].
  - replace ((e * c) * (e * c) * 1 * (a * a + b * b))
      with (e * e * (c * c) * (a * a + b * b)) by ring.
    replace (e * e * ((u * u + c * v * (c * v)) * (a * a + b * b)))
      with (e * e * (u * u + c * v * (c * v)) * (a * a + b * b)) by ring.
    apply Rmult_le_compat_r; [exact N |].
    apply Rmult_le_compat_l; [apply Rle_0_sqr | exact B].
Qed.

(* C4. one tone: output against the ideal delayed input *)
Theorem tone_error : forall n h e w tau0 p q t,
  0 <= h < PI / 2 -> 0 <= e -> 1 <= (1 + e) * cos h -> 0 < w ->
  w * tau0 = 2 * INR n * sin h ->
  Rabs (wave w (out_re (2 * INR n * h) (cos h) p q)
               (out_im (2 * INR n * h) (cos h) p q) t
        - delay tau0 (wave w p q) t)
  <= e * sqrt (p * p + q * q) * (1 + w * tau0).
Proof.
  intros n h e w tau0 p q t Hh He Hec Hw Heq.
  pose proof (delay_bounds n h Hh) as [L _].
  pose proof (sections_enough n h e Hh He Hec) as U.
  rewrite <- Heq in L, U.
  set (th := 2 * INR n * h) in *.
  assert (Hc : 0 < cos h <= 1).
  { pose proof PI_RGT_0. destruct (COS_bound h). pose proof Hh as [G0 G1].
    assert (0 < cos h) by (apply cos_gt_0; lra). split; lra. }
  destruct (out_back th (cos h) p q Hc) as [Ep1 Ep2].
  remember (out_re th (cos h) p q) as a eqn:Ha.
  remember (out_im th (cos h) p q) as b eqn:Hb.
  clear Ha Hb.
  pose proof (key (cos th) (sin th) (cos h) a b e (cs1 th) Hc He Hec) as K.
  rewrite Ep1, Ep2 in K.
  set (mr := cos th * p + sin th * q) in *.
  set (mi := - sin th * p + cos th * q) in *.
  assert (R1 : wave w mr mi t = delay (th / w) (wave w p q) t).
  { pose proof (rot_is_delay w (th / w) p q t) as R.
    replace (w * (th / w)) with th in R by (field; apply Rgt_not_eq, Hw). exact R. }
  replace (wave w a b t - delay tau0 (wave w p q) t)
    with ((wave w a b t - wave w mr mi t)
          + (delay (th / w) (wave w p q) t - delay tau0 (wave w p q) t))
    by (rewrite R1; ring).
  eapply Rle_trans; [apply Rabs_triang |].
  replace (e * sqrt (p * p + q * q) * (1 + w * tau0))
    with (e * sqrt (p * p + q * q)
          + sqrt (p * p + q * q) * (e * (w * tau0))) by ring.
  apply Rplus_le_compat.
  - replace (wave w a b t - wave w mr mi t)
      with ((a - mr) * cos (w * t) - (b - mi) * sin (w * t))
      by (unfold wave; ring).
    eapply Rle_trans; [apply amp |].
    replace (e * sqrt (p * p + q * q))
      with (sqrt (e * e * (p * p + q * q))).
    + apply sqrt_le_1_alt. exact K.
    + rewrite sqrt_mult.
      * rewrite sqrt_square by assumption. reflexivity.
      * apply Rle_0_sqr.
      * apply Rplus_le_le_0_compat; apply Rle_0_sqr.
  - unfold delay, wave.
    eapply Rle_trans; [apply phase_shift |].
    replace (w * (t - th / w) - w * (t - tau0)) with (w * tau0 - th)
      by (field; apply Rgt_not_eq, Hw).
    apply Rmult_le_compat_l; [apply sqrt_pos |].
    apply Rabs_le. split; lra.
Qed.

(* C5. any finite sum of tones through the same circuit *)
Record tone := Tone { tw : R; hh : R; tp : R; tq : R }.
Definition good (n : nat) (e tau0 : R) (k : tone) :=
  0 <= hh k < PI / 2 /\ 1 <= (1 + e) * cos (hh k) /\ 0 < tw k /\
  tw k * tau0 = 2 * INR n * sin (hh k).
Definition tin (k : tone) (t : R) := wave (tw k) (tp k) (tq k) t.
Definition tout (n : nat) (k : tone) (t : R) :=
  wave (tw k) (out_re (2 * INR n * hh k) (cos (hh k)) (tp k) (tq k))
              (out_im (2 * INR n * hh k) (cos (hh k)) (tp k) (tq k)) t.
Definition tbound (e tau0 : R) (k : tone) :=
  e * sqrt (tp k * tp k + tq k * tq k) * (1 + tw k * tau0).
Fixpoint total (f : tone -> R) (l : list tone) : R :=
  match l with [] => 0 | k :: r => f k + total f r end.

Lemma two_sum : forall a b c d x y,
  Rabs (a - c) <= x -> Rabs (b - d) <= y -> Rabs (a + b - (c + d)) <= x + y.
Proof.
  intros a b c d x y H1 H2.
  replace (a + b - (c + d)) with ((a - c) + (b - d)) by ring.
  eapply Rle_trans; [apply Rabs_triang |]. lra.
Qed.

Theorem multi_error : forall n e tau0 l t, 0 <= e ->
  Forall (good n e tau0) l ->
  Rabs (total (fun k => tout n k t) l
        - delay tau0 (fun s => total (fun k => tin k s) l) t)
  <= total (tbound e tau0) l.
Proof.
  intros n e tau0 l t He HF. unfold delay.
  induction HF as [| k r Hk Hr IH]; cbn [total].
  - replace (0 - 0) with 0 by ring. rewrite Rabs_R0. lra.
  - apply two_sum; [| exact IH].
    destruct Hk as (H1 & H2 & H3 & H4).
    exact (tone_error n (hh k) e (tw k) tau0 (tp k) (tq k) t H1 He H2 H3 H4).
Qed.

Print Assumptions closed_solves.
Print Assumptions tone_error.
Print Assumptions multi_error.
