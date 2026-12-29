(* line_v1.v 2026-12-29 : a finite T-section LC ladder is exactly a line.
   Builds on asset_v1. Math only; node laws are modelling assumptions.
   h is fixed by frequency: sin h = omega*sqrt(L*C)/2 per section. *)
Require Import Reals Lra List.
Require Import asset_v1.
Import ListNotations.
Local Open Scope R_scope.

Definition line (th W : R) (y : st) : st :=
  let (a, b, c, d) := y in
  S4 (cos th * a - W * sin th * d)
     (cos th * b + W * sin th * c)
     (cos th * c - sin th * b / W)
     (cos th * d + sin th * a / W).

(* one section: half series L, shunt C, half series L *)
Definition tcell (h Z0 : R) : list stg :=
  [Stg 0 (Z0 * sin h) 0 (2 * sin h / Z0); Stg 0 (Z0 * sin h) 0 0].

Fixpoint cells (n : nat) (h Z0 : R) : list stg :=
  match n with O => [] | S k => tcell h Z0 ++ cells k h Z0 end.

Theorem cell_line : forall h Z0 y, Z0 <> 0 -> cos h <> 0 ->
  run (tcell h Z0) y = line (2 * h) (Z0 * cos h) y.
Proof.
  intros h Z0 [a b c d] HZ Hc.
  assert (K : cos h * cos h = 1 - sin h * sin h).
  { pose proof (sin2_cos2 h) as P. unfold Rsqr in P. lra. }
  assert (E : cos (2 * h) = 1 - 2 * sin h * sin h).
  { rewrite cos_2a_sin. ring. }
  unfold tcell. cbn [run]. cbv beta iota delta [step series shunt line].
  rewrite E. rewrite sin_2a.
  assert (P : Z0 * cos h * (2 * sin h * cos h)
              = 2 * Z0 * sin h * (1 - sin h * sin h)).
  { rewrite <- K. ring. }
  rewrite P. f_equal; field; repeat split; assumption.
Qed.

Lemma line_add : forall a b W y, W <> 0 ->
  line a W (line b W y) = line (a + b) W y.
Proof.
  intros a b W [p q r s] HW. unfold line.
  rewrite cos_plus, sin_plus. f_equal; field; assumption.
Qed.

Lemma line_0 : forall W y, W <> 0 -> line 0 W y = y.
Proof.
  intros W [p q r s] HW. unfold line.
  rewrite cos_0, sin_0. f_equal; field; assumption.
Qed.

(* B1. n sections = one line, exactly *)
Theorem cells_line : forall n h Z0 y, Z0 <> 0 -> cos h <> 0 ->
  run (cells n h Z0) y = line (2 * INR n * h) (Z0 * cos h) y.
Proof.
  intros n h Z0 y HZ Hc.
  assert (HW : Z0 * cos h <> 0).
  { apply Rmult_integral_contrapositive_currified; assumption. }
  induction n as [| n IH]; cbn [cells].
  - cbn [run]. replace (2 * INR 0 * h) with 0 by (simpl; ring).
    rewrite line_0; [reflexivity | assumption].
  - rewrite run_app. rewrite IH. rewrite cell_line by assumption.
    rewrite line_add by assumption.
    replace (2 * h + 2 * INR n * h) with (2 * INR (S n) * h)
      by (rewrite S_INR; ring).
    reflexivity.
Qed.

(* B2. forward and backward waves *)
Definition fwd_re W (y : st) := (vr y + W * ir y) / 2.
Definition fwd_im W (y : st) := (vi y + W * ii y) / 2.
Definition bwd_re W (y : st) := (vr y - W * ir y) / 2.
Definition bwd_im W (y : st) := (vi y - W * ii y) / 2.

Theorem waves_rotate : forall th W y, W <> 0 ->
  fwd_re W (line th W y) = cos th * fwd_re W y - sin th * fwd_im W y /\
  fwd_im W (line th W y) = sin th * fwd_re W y + cos th * fwd_im W y /\
  bwd_re W (line th W y) = cos th * bwd_re W y + sin th * bwd_im W y /\
  bwd_im W (line th W y) = - sin th * bwd_re W y + cos th * bwd_im W y.
Proof.
  intros th W [a b c d] HW.
  unfold fwd_re, fwd_im, bwd_re, bwd_im, line. cbn [vr vi ir ii].
  repeat split; field; assumption.
Qed.

Theorem state_from_waves : forall W y,
  vr y = fwd_re W y + bwd_re W y /\ vi y = fwd_im W y + bwd_im W y /\
  W * ir y = fwd_re W y - bwd_re W y /\ W * ii y = fwd_im W y - bwd_im W y.
Proof.
  intros W [a b c d]. unfold fwd_re, fwd_im, bwd_re, bwd_im.
  cbn [vr vi ir ii]. repeat split; field.
Qed.

Theorem load_reflect : forall W Rl p q, Rl + W <> 0 ->
  let y := S4 (Rl * p) (Rl * q) p q in
  bwd_re W y = (Rl - W) / (Rl + W) * fwd_re W y /\
  bwd_im W y = (Rl - W) / (Rl + W) * fwd_im W y.
Proof.
  intros W Rl p q H. cbv zeta.
  unfold fwd_re, fwd_im, bwd_re, bwd_im. cbn [vr vi ir ii].
  split; field; assumption.
Qed.

(* B3. time signals: a phase rotation is a delay *)
Definition wave (w p q t : R) := p * cos (w * t) - q * sin (w * t).
Definition delay (tau : R) (u : R -> R) (t : R) := u (t - tau).

Theorem rot_is_delay : forall w tau p q t,
  wave w (cos (w * tau) * p + sin (w * tau) * q)
        (- sin (w * tau) * p + cos (w * tau) * q) t
  = delay tau (wave w p q) t.
Proof.
  intros. unfold wave, delay.
  replace (w * (t - tau)) with (w * t - w * tau) by ring.
  rewrite cos_minus, sin_minus. ring.
Qed.

Lemma back_one : forall th,
  cos th = cos (th + th) * cos th + sin (th + th) * sin th /\
  sin th = sin (th + th) * cos th - cos (th + th) * sin th.
Proof.
  intro th. split.
  - rewrite <- cos_minus. f_equal. ring.
  - rewrite <- sin_minus. f_equal. ring.
Qed.

Lemma rot_cancel_re : forall th f g,
  cos (th + th) * (cos th * f - sin th * g)
  + sin (th + th) * (sin th * f + cos th * g)
  = cos th * f + sin th * g.
Proof.
  intros. destruct (back_one th) as [c s].
  transitivity ((cos (th + th) * cos th + sin (th + th) * sin th) * f
                + (sin (th + th) * cos th - cos (th + th) * sin th) * g).
  - ring.
  - rewrite <- c, <- s. reflexivity.
Qed.

Lemma rot_cancel_im : forall th f g,
  - sin (th + th) * (cos th * f - sin th * g)
  + cos (th + th) * (sin th * f + cos th * g)
  = - sin th * f + cos th * g.
Proof.
  intros. destruct (back_one th) as [c s].
  transitivity (- (sin (th + th) * cos th - cos (th + th) * sin th) * f
                + (cos (th + th) * cos th + sin (th + th) * sin th) * g).
  - ring.
  - rewrite <- s, <- c. reflexivity.
Qed.

(* B4. the echo at the input of the loaded ladder *)
Theorem ladder_echo : forall n h Z0 Rl p q w t,
  Z0 <> 0 -> cos h <> 0 -> w <> 0 -> Rl + Z0 * cos h <> 0 ->
  let W := Z0 * cos h in
  let x := run (cells n h Z0) (S4 (Rl * p) (Rl * q) p q) in
  wave w (bwd_re W x) (bwd_im W x) t
  = (Rl - W) / (Rl + W)
    * delay (2 * (2 * INR n * h) / w) (wave w (fwd_re W x) (fwd_im W x)) t.
Proof.
  intros n h Z0 Rl p q w t HZ Hc Hw HR W x.
  assert (HW : W <> 0).
  { unfold W. apply Rmult_integral_contrapositive_currified; assumption. }
  assert (Ex : x = line (2 * INR n * h) W (S4 (Rl * p) (Rl * q) p q)).
  { unfold x, W. apply cells_line; assumption. }
  rewrite Ex. set (th := 2 * INR n * h).
  rewrite <- rot_is_delay.
  replace (w * (2 * th / w)) with (th + th) by (field; assumption).
  destruct (waves_rotate th W (S4 (Rl * p) (Rl * q) p q) HW)
    as (H1 & H2 & H3 & H4).
  rewrite H1, H2, H3, H4.
  pose proof (load_reflect W Rl p q HR) as L. cbv zeta in L.
  destruct L as [L1 L2].
  rewrite L1, L2.
  rewrite rot_cancel_re, rot_cancel_im.
  unfold wave. ring.
Qed.

(* B5. how far the finite ladder is from the ideal delay *)
Lemma sin_below : forall h, 0 <= h -> sin h <= h.
Proof.
  intros h [H0 | H0].
  - destruct (MVT_cor2 (fun x => x - sin x) (fun x => 1 - cos x) 0 h H0)
      as [c [E _]].
    + intros c _. cbv beta. apply (derivable_pt_lim_minus id sin).
      * apply derivable_pt_lim_id.
      * apply derivable_pt_lim_sin.
    + cbv beta in E. rewrite sin_0 in E.
      pose proof (COS_bound c) as B.
      assert (0 <= (1 - cos c) * h) by (apply Rmult_le_pos; lra).
      lra.
  - subst h. rewrite sin_0. lra.
Qed.

Lemma h_cos_below_sin : forall h, 0 <= h < PI / 2 -> h * cos h <= sin h.
Proof.
  intros h [[H0 | H0] H1].
  - destruct (MVT_cor2 (fun x => x * cos x - sin x)
                (fun x => - (x * sin x)) 0 h H0) as [c [E [C1 C2]]].
    + intros c _. cbv beta.
      replace (- (c * sin c))
        with ((1 * cos c + c * (- sin c)) - cos c) by ring.
      apply (derivable_pt_lim_minus (fun x => x * cos x) sin).
      * apply (derivable_pt_lim_mult id cos).
        -- apply derivable_pt_lim_id.
        -- apply derivable_pt_lim_cos.
      * apply derivable_pt_lim_sin.
    + cbv beta in E. rewrite sin_0 in E.
      pose proof PI_RGT_0 as HP.
      assert (Sp : 0 < sin c) by (apply sin_gt_0; lra).
      assert (0 <= c * sin c * h).
      { apply Rmult_le_pos; [apply Rmult_le_pos |]; lra. }
      lra.
  - subst h. rewrite sin_0. lra.
Qed.

Theorem delay_bounds : forall n h, 0 <= h < PI / 2 ->
  2 * INR n * sin h <= 2 * INR n * h /\
  2 * INR n * h * cos h <= 2 * INR n * sin h.
Proof.
  intros n h H. pose proof (pos_INR n) as N. split.
  - apply Rmult_le_compat_l; [lra | apply sin_below; lra].
  - replace (2 * INR n * h * cos h) with (2 * INR n * (h * cos h)) by ring.
    apply Rmult_le_compat_l; [lra | apply h_cos_below_sin; assumption].
Qed.

Theorem sections_enough : forall n h e, 0 <= h < PI / 2 -> 0 <= e ->
  1 <= (1 + e) * cos h ->
  2 * INR n * h <= (1 + e) * (2 * INR n * sin h).
Proof.
  intros n h e H He Hc.
  destruct (delay_bounds n h H) as [_ U].
  pose proof (pos_INR n) as N.
  assert (T : 0 <= 2 * INR n * h) by (apply Rmult_le_pos; lra).
  assert (A : 0 <= (2 * INR n * h) * ((1 + e) * cos h - 1))
    by (apply Rmult_le_pos; lra).
  assert (B : 0 <= (1 + e) * (2 * INR n * sin h - 2 * INR n * h * cos h))
    by (apply Rmult_le_pos; lra).
  lra.
Qed.

Print Assumptions cells_line.
Print Assumptions ladder_echo.
Print Assumptions delay_bounds.
Print Assumptions sections_enough.
