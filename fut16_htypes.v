(** * Futamura probe 16, part C: head types from soundness up to a height.

    The typing proofs of the walk's rules (fut11_twalk.v, fut11_cwalk.v),
    with the soundness of the one application each rule computes as a
    hypothesis, in place of the soundness of the whole ontology.  Then
    [cwh_head_types]: a rewrite in [CWh R k] keeps every type application,
    given only [app_sound_upto k]. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates self_typing
  paper_ontology fut_mix fut_mix_sound3 fut_tmix fut5_mix fut6_mix fut7_opt fut9_typed.
From BigStep Require Import fut11_walk fut11_twalk fut11_cwalk.
From BigStep Require Import fut16_lwalk fut16_hsound2.
Set Default Proof Using "Type".

Section HT.
Variable O : Combination.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).
Local Notation "F # U" := (tp O @ F @r U) (at level 45, left associativity).

Lemma pair_Ps_h : forall c s d w, (forall C S D, c : C -> s : S -> C # S ==> Sm D -> d : D) ->
  Pm O d w -> Ps O ('K1 ('S2['I,'K1 c])) (pairv s) w.
Proof.
  intros c s d w Hsnd IH G' F' U V W R Hg Hf HV HW HR _.
  destruct (type_K1_inv O _ _ Hg) as [A [-> HA]].
  pose proof (tp_K1_inv O _ _ _ HV) as ->.
  destruct (val_S2_inv O _ _ _ HA eq_refl) as [GI [FC [-> [HI HKc]]]].
  rewrite (val_conc O _ _ HI eq_refl) in *.
  destruct (type_K1_inv O _ _ HKc) as [C [-> Hc]].
  unfold pairv in Hf.
  destruct (val_S2_inv O _ _ _ Hf eq_refl) as [G0 [F0 [-> [HG0 HF0]]]].
  rewrite (val_conc O _ _ HF0 eq_refl) in *.
  destruct (type_K1_inv O _ _ HG0) as [X [-> HX]].
  destruct (val_S1_inv O _ _ HX) as [Y0 [-> HY0]].
  destruct (val_S2_inv O _ _ _ HY0 eq_refl) as [GI2 [FS [-> [HI2 HKs]]]].
  rewrite (val_conc O _ _ HI2 eq_refl) in *.
  destruct (type_K1_inv O _ _ HKs) as [S [-> Hs]].
  destruct (tp_S2_inv' O _ _ _ _ HW eq_refl) as [V0 [W0 [H1 [H2 H3]]]].
  apply (tp_K1_inv O) in H1; subst V0.
  apply (tp_stem_inv O) in H2; destruct H2 as [_ ->].
  apply (tp_stem_inv O) in H3; destruct H3 as [_ ->].
  destruct (tp_S2_inv' O _ _ _ _ HR eq_refl) as [V1 [W1 [H4 [H5 H6]]]].
  apply (tp_I_inv O) in H4; subst V1. apply (tp_K1_inv O) in H5; subst W1.
  destruct (tp_S2_inv' O _ _ _ _ H6 eq_refl) as [V2 [W2 [H7 [H8 H9]]]].
  apply (tp_K1_inv O) in H8; subst W2.
  destruct (tp_S2_inv' O _ _ _ _ H7 eq_refl) as [V3 [W3 [H10 [H11 H12]]]].
  apply (tp_I_inv O) in H10; subst V3. apply (tp_K1_inv O) in H11; subst W3.
  exact (IH V2 U R (Hsnd C S V2 Hc Hs H12) H9).
Qed.

Lemma unfold_Ps_h : forall b s c w, (forall B ZT C, b : B -> Z b : ZT -> B # ZT ==> Sm C -> c : C) ->
  Pm O ('S2['K1 c, pairv s]) w -> Ps O ('K1 (Z b)) (pairv s) w.
Proof.
  intros b s c w Hsnd IH G' F' U V W R Hg Hf HV HW HR _.
  destruct (type_K1_inv O _ _ Hg) as [ZT [-> HZ]].
  pose proof (tp_K1_inv O _ _ _ HV) as ->.
  pose proof HZ as HZ0. unfold Z in HZ.
  destruct (val_S2_inv O _ _ _ HZ eq_refl) as [X1 [I1 [-> [HX1 HI1]]]].
  rewrite (val_conc O _ _ HI1 eq_refl) in *.
  destruct (val_S2_inv O _ _ _ HX1 eq_refl) as [KSA [KY [-> [HSA HY]]]].
  rewrite (val_conc O _ _ HSA eq_refl) in *.
  destruct (type_K1_inv O _ _ HY) as [YT [-> HYT]].
  destruct (val_S2_inv O _ _ _ HYT eq_refl) as [KB [BZ [-> [HKB HBZ]]]].
  rewrite (val_conc O _ _ HBZ eq_refl) in *.
  destruct (type_K1_inv O _ _ HKB) as [B [-> Hb]].
  destruct (tp_S2_inv' O _ _ _ _ HR eq_refl) as [V1 [W1 [H1 [H2 H3]]]].
  apply tp_I_inv in H2; subst W1.
  destruct (tp_S2_inv' O _ _ _ _ H1 eq_refl) as [V2 [W2 [H4 [H5 H6]]]].
  apply (tp_K1_inv O) in H4; subst V2. apply (tp_K1_inv O) in H5; subst W2.
  unfold self_apply in H6.
  destruct (tp_S2_inv' O _ _ _ _ H6 eq_refl) as [V3 [W3 [H7 [H8 H9]]]].
  apply tp_I_inv in H7; apply tp_I_inv in H8; subst V3 W3.
  destruct (tp_S2_inv' O _ _ _ _ H9 eq_refl) as [V4 [W4 [H10 [H11 H12]]]].
  apply (tp_K1_inv O) in H10; subst V4.
  apply bz_tp_inv in H11; subst W4.
  pose proof (Hsnd B _ V1 Hb HZ0 H12) as HcT.
  assert (Hk : 'K1 c : 'K1 V1) by (apply infer_fork; [reflexivity|apply infer_leaf|exact HcT|reflexivity]).
  destruct (S2_typed O ('K1 c) (pairv s) ('K1 V1) F' eq_refl Hk Hf) as [Ht HL].
  apply (IH _ U R Ht).
  exact (tp_S2_fwd O _ _ U V1 W R HL (tp_K1_fwd O V1 U) HW H3).
Qed.

Theorem cwh_head_types : forall R k, app_sound_upto O k -> forall h h', CWh R k h h' -> Pm O h h'.
Proof.
  intros R k Hk.
  apply (CWh_ind2 R k (fun h h' _ => Pm O h h') (fun g f w _ => Ps O g f w)).
  - intros v H U V Hh HV; eauto.
  - (* S2 *)
    intros g f g' f' w Etg Tg IHg Tf IHf Ts IHs Hrw H U R' Hh HR.
    apply infer_inv in Hh; inversion Hh as [| | |a b X1 F Ht Ha Hb HL]; subst; [cbn in Etg; discriminate|].
    apply infer_inv in Ha; inversion Ha as [|u G Hg| |]; subst.
    assert (HLo : label_of ('S2[G,F]) = None)
      by (rewrite label_pair_of in HL; destruct (label_of _); [discriminate|reflexivity]).
    destruct (tp_S2_inv O G F U R' HLo HR) as [V [W [HV [HW HVW]]]].
    destruct (IHg G U V Hg HV) as [G' [Hg' HV']].
    destruct (IHf F U W Hb HW) as [F' [Hf' HW']].
    exact (IHs G' F' U V W R' Hg' Hf' HV' HW' HVW (fun _ => Hrw)).
  - intros g f _; apply Ps_S2.
  - (* static *)
    intros a b c _ Ha [j [Hjk Hab]] G' F' U V W R' Hg Hf HV HW HR _.
    destruct (type_K1_inv O a G' Hg) as [A [-> HA]].
    destruct (type_K1_inv O b F' Hf) as [B [-> HB]].
    pose proof (tp_K1_inv O _ _ _ HV) as ->; pose proof (tp_K1_inv O _ _ _ HW) as ->.
    pose proof (Hk j a b c A B R' Hjk Hab HA HB HR) as Hc.
    exists ('K1 R'); split; [apply infer_fork; [reflexivity|apply infer_leaf|exact Hc|reflexivity]|apply tp_K1_fwd].
  - intros a b _; apply Ps_S2.
  - (* eta *)
    intros a a' _ Ta IHa G' F' U V W R' Hg Hf HV HW HR _.
    destruct (type_K1_inv O a G' Hg) as [A [-> HA]].
    pose proof (tp_K1_inv O _ _ _ HV) as ->.
    pose proof (eval_deterministic _ _ Hf _ (I_self_typed O)) as E; inversion E; subst F'.
    pose proof (eval_deterministic _ _ HW _ (app_I O U)) as E2; inversion E2; subst W.
    exact (IHa A U R' HA HR).
  - intros c s d w _ [j [Hjk Hd]] _ IH.
    apply (pair_Ps_h c s d w); [|exact IH]. intros C S D Hc Hs HD; exact (Hk j c s d C S D Hjk Hd Hc Hs HD).
  - intros b s c w _ [j [Hjk Hc]] _ IH.
    apply (unfold_Ps_h b s c w); [|exact IH]. intros B ZT C Hb HZ HC; exact (Hk j b (Z b) c B ZT C Hjk Hc Hb HZ HC).
  - intros a f _ _ _ _; apply Ps_S2.
Qed.
End HT.
