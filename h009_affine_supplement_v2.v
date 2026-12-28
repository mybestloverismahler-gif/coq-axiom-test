(* h009_affine_supplement_v2.v  (2026-12-27)
   v1 は Coquelicot が無く実行できず。v2 は Coq 標準ライブラリのみ。
   機械実行の結果が出るまで保証に数えない。
   限定: 凍結範囲 [0,L] より強く、実数全体で微分可能と仮定する。 *)
Require Import Reals Lra.
Open Scope R_scope.

Lemma zero_derivative_constant :
  forall f : R -> R, (forall x, derivable_pt_lim f x 0) -> forall a b, f a = f b.
Proof.
  intros f H a b.
  destruct (Rtotal_order a b) as [Hl | [He | Hg]].
  - destruct (MVT_cor2 f (fun _ => 0) a b Hl (fun c _ => H c)) as [c [E _]].
    cbv beta in E. lra.
  - now subst.
  - destruct (MVT_cor2 f (fun _ => 0) b a Hg (fun c _ => H c)) as [c [E _]].
    cbv beta in E. lra.
Qed.

Theorem h009_affine_whole_line :
  forall (L v0 vL : R) (y y' : R -> R),
    0 < L ->
    (forall x, derivable_pt_lim y x (y' x)) ->
    (forall x, derivable_pt_lim y' x 0) ->
    y 0 = v0 -> y L = vL ->
    forall x, y x = v0 + (vL - v0) * x / L.
Proof.
  intros L v0 vL y y' HL Hy Hy' H0 HLv x.
  assert (Hm : forall t, y' t = y' 0)
    by (intro t; apply (zero_derivative_constant y' Hy')).
  assert (Hg : forall t, derivable_pt_lim (fun s => y s - y' 0 * s) t 0).
  { intro t.
    assert (D : derivable_pt_lim (minus_fct y (mult_real_fct (y' 0) id)) t
                                 (y' t - y' 0 * 1)).
    { apply derivable_pt_lim_minus.
      - apply Hy.
      - apply derivable_pt_lim_scal. apply derivable_pt_lim_id. }
    replace (y' t - y' 0 * 1) with 0 in D by (rewrite (Hm t); ring).
    exact D. }
  pose proof (zero_derivative_constant _ Hg x 0) as E1.
  pose proof (zero_derivative_constant _ Hg L 0) as E2.
  cbv beta in E1, E2.
  rewrite H0 in E1, E2. rewrite HLv in E2.
  assert (Hs : vL - v0 = y' 0 * L) by lra.
  rewrite Hs.
  replace (y' 0 * L * x / L) with (y' 0 * x) by (field; lra).
  lra.
Qed.

Print Assumptions zero_derivative_constant.
Print Assumptions h009_affine_whole_line.
