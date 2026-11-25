(** * Futamura probe 19, part C4: the untagging walk keeps every type application.

    The three new rewrites need one fact of the ontology beyond soundness
    of application: each declaration of a function type is sound by
    typing ([fun_by_typing]).  It holds for every ontology whose function
    rows are [fun_D] ([fun_decl_sound_by_typing]), so for [OLont]. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates self_typing
  paper_ontology fut_mix fut_mix_sound3 fut_tmix fut5_mix fut6_mix fut7_opt fut9_typed.
From BigStep Require Import fut11_walk fut11_twalk fut11_cwalk fut16_lwalk fut16_hsound2 fut16_htypes.
From BigStep Require Import fut19_uwalk fut19_usound fut19_usound2.
Set Default Proof Using "Type".

Definition fun_by_typing (O : Combination) : Prop :=
  forall r D, O @ Fk fun_nm r @r tp O ==> Sm D -> decl_sound_by_typing O (Fk fun_nm r) D.

Section UT.
Variable O : Combination.
Hypothesis HFun : fun_by_typing O.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).
Local Notation "F # U" := (tp O @ F @r U) (at level 45, left associativity).

(** [Ps] with the hypothesis that the result is not reserved. *)
Definition Ps2 (g f w : Combination) : Prop :=
  forall G' F' U V W R, g : G' -> f : F' -> G' # U ==> Sm V -> F' # U ==> Sm W -> V # W ==> Sm R ->
    reservedb w = false -> exists W', w : W' /\ W' # U ==> Sm R.

Lemma Ps_Ps2 : forall g f w, Ps O g f w -> Ps2 g f w.
Proof. intros g f w H G' F' U V W R Hg Hf HV HW HR Hr; exact (H G' F' U V W R Hg Hf HV HW HR (fun _ => Hr)). Qed.

(** A function's type application is its carrier's. *)
Lemma fun_tag_app : forall c r T U R, 'tagged[c, Fk fun_nm r] : T -> T # U ==> Sm R ->
  exists C, c : C /\ C # U ==> Sm R.
Proof using HFun.
  intros c r T U R Ht HR.
  apply infer_inv in Ht; inversion Ht as [| |c' n F D Hn Hc HD HG|u1 u2 U1 U2 E _ _ _]; subst;
    [|cbn in E; discriminate E].
  apply tp_inv in HR; inversion HR; subst;
    try (match goal with H' : label_of _ = None |- _ => cbn in H'; discriminate H' end).
  match goal with H1 : O @ _ @r tp O ==> Sm ?D', H2 : elim_of @ ?D' @r _ @r _ @r _ ==> _ |- _ =>
    pose proof (eval_deterministic _ _ H1 _ HD) as E; inversion E; subst;
    exists F; split; [exact Hc|exact (HFun r D HD F U R HG H2)] end.
Qed.

Lemma Pm_strip : forall v w, Pm O (strip v) w -> Pm O v w.
Proof using HFun.
  intros v w H; unfold strip in H.
  destruct (fun_car_cases v) as [E|[c E]]; rewrite E in H; [exact H|].
  destruct (fun_car_some _ _ E) as [r ->].
  intros T U R Hv HR. destruct (fun_tag_app c r T U R Hv HR) as [C [Hc HC]]. exact (H C U R Hc HC).
Qed.

(** A fork [S2[K1 a, f]] with [f] typed is neither a tag nor a label. *)
Lemma reserved_K1 : forall a f F, f : F -> reservedb ('S2['K1 a, f]) = false.
Proof.
  intros a f F Hf; unfold reservedb.
  destruct (tag_of ('S2['K1 a, f])) as [[x n]|] eqn:E.
  - apply tag_of_some in E. injection E as _ ->. exfalso; exact (bare_label_untyped O n F Hf).
  - reflexivity.
Qed.

Lemma untagl_Ps : forall c r f w, Pm O ('S2['K1 c, f]) w -> Ps2 ('K1 ('tagged[c, Fk fun_nm r])) f w.
Proof using HFun.
  intros c r f w IH G' F' U V W R Hg Hf HV HW HR _.
  destruct (type_K1_inv O _ _ Hg) as [T [-> HT]].
  pose proof (tp_K1_inv O _ _ _ HV) as ->.
  destruct (fun_tag_app c r T W R HT HR) as [C [Hc HC]].
  assert (Hk : 'K1 c : 'K1 C) by (apply infer_fork; [reflexivity|apply infer_leaf|exact Hc|reflexivity]).
  destruct (S2_typed O ('K1 c) f ('K1 C) F' (reserved_K1 c f F' Hf) Hk Hf) as [Ht HL].
  apply (IH _ U R Ht). exact (tp_S2_fwd O _ _ U C W R HL (tp_K1_fwd O C U) HW HC).
Qed.

Lemma untagr_Ps : forall a c r w, Pm O ('S2['K1 a, c]) w -> Ps2 ('K1 a) ('tagged[c, Fk fun_nm r]) w.
Proof using HFun.
  intros a c r w IH G' F' U V W R Hg Hf HV HW HR _.
  destruct (fun_tag_app c r F' U W Hf HW) as [C [Hc HC]].
  destruct (S2_typed O ('K1 a) c G' C (reserved_K1 a c C Hc) Hg Hc) as [Ht HL].
  apply (IH _ U R Ht). exact (tp_S2_fwd O _ _ U V W R HL HV HC HR).
Qed.

Lemma wait_Ps : forall M N s p w, (forall TM TN P, M : TM -> N : TN -> TM # TN ==> Sm P -> p : P) ->
  Pm O ('S2['K1 p, pairv s]) w -> Ps2 ('K1 ('wait[M,N])) (pairv s) w.
Proof.
  intros M N s p w Hsnd IH G' F' U V W R Hg Hf HV HW HR _.
  destruct (type_K1_inv O _ _ Hg) as [T [-> HT]].
  pose proof (tp_K1_inv O _ _ _ HV) as ->.
  destruct (val_S2_inv O _ _ _ HT eq_refl) as [X1 [I1 [-> [HX1 HI1]]]].
  rewrite (val_conc O _ _ HI1 eq_refl) in *.
  destruct (val_S2_inv O _ _ _ HX1 eq_refl) as [KM [KN [-> [HKM HKN]]]].
  destruct (type_K1_inv O _ _ HKM) as [TM [-> HM]].
  destruct (type_K1_inv O _ _ HKN) as [TN [-> HN]].
  destruct (tp_S2_inv' O _ _ _ _ HR eq_refl) as [V1 [W1 [H1 [H2 H3]]]].
  apply tp_I_inv in H2; subst W1.
  destruct (tp_S2_inv' O _ _ _ _ H1 eq_refl) as [V2 [W2 [H4 [H5 H6]]]].
  apply (tp_K1_inv O) in H4; subst V2. apply (tp_K1_inv O) in H5; subst W2.
  pose proof (Hsnd TM TN V1 HM HN H6) as Hp.
  assert (Hk : 'K1 p : 'K1 V1) by (apply infer_fork; [reflexivity|apply infer_leaf|exact Hp|reflexivity]).
  destruct (S2_typed O ('K1 p) (pairv s) ('K1 V1) F' eq_refl Hk Hf) as [Ht HL].
  apply (IH _ U R Ht).
  exact (tp_S2_fwd O _ _ U V1 W R HL (tp_K1_fwd O V1 U) HW H3).
Qed.

Theorem uwh_head_types : forall k, app_sound_upto O k -> forall h h', UWh k h h' -> Pm O h h'.
Proof using HFun.
  intros k Hk.
  apply (UWh_ind2 k (fun h h' _ => Pm O h h') (fun g f w _ => Ps2 g f w)).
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
    exact (IHs G' F' U V W R' Hg' Hf' HV' HW' HVW Hrw).
  - intros g f; apply Ps_Ps2, Ps_S2.
  - (* static *)
    intros a b c [j [Hjk Hab]] G' F' U V W R' Hg Hf HV HW HR _.
    destruct (type_K1_inv O a G' Hg) as [A [-> HA]].
    destruct (type_K1_inv O b F' Hf) as [B [-> HB]].
    pose proof (tp_K1_inv O _ _ _ HV) as ->; pose proof (tp_K1_inv O _ _ _ HW) as ->.
    pose proof (Hk j a b c A B R' Hjk Hab HA HB HR) as Hc.
    exists ('K1 R'); split; [apply infer_fork; [reflexivity|apply infer_leaf|exact Hc|reflexivity]|apply tp_K1_fwd].
  - (* eta *)
    intros a w _ IHa G' F' U V W R' Hg Hf HV HW HR _.
    destruct (type_K1_inv O a G' Hg) as [A [-> HA]].
    pose proof (tp_K1_inv O _ _ _ HV) as ->.
    pose proof (eval_deterministic _ _ Hf _ (I_self_typed O)) as E; inversion E; subst F'.
    pose proof (eval_deterministic _ _ HW _ (app_I O U)) as E2; inversion E2; subst W.
    exact (Pm_strip a w IHa A U R' HA HR).
  - intros c s d w [j [Hjk Hd]] _ IH. apply Ps_Ps2.
    apply (pair_Ps_h O c s d w); [|exact (Pm_strip d w IH)].
    intros C S D Hc Hs HD; exact (Hk j c s d C S D Hjk Hd Hc Hs HD).
  - intros b s c w [j [Hjk Hc]] _ IH. apply Ps_Ps2.
    apply (unfold_Ps_h O b s c w); [|exact (Pm_strip _ w IH)].
    intros B ZT C Hb HZ HC; exact (Hk j b (Z b) c B ZT C Hjk Hc Hb HZ HC).
  - intros M N s p w [j [Hjk Hp]] _ IH.
    apply (wait_Ps M N s p w); [|exact IH].
    intros TM TN P HM HN HP; exact (Hk j M N p TM TN P Hjk Hp HM HN HP).
  - intros c r f w _ IH; exact (untagl_Ps c r f w IH).
  - intros a c r w _ IH; exact (untagr_Ps a c r w IH).
Qed.
End UT.

Lemma app_sound_all : forall O, ontology_sound O -> forall k, app_sound_upto O k.
Proof.
  intros O HO k j f u w F U R _ Hj Hf Hu HR.
  exact (tp_sound O HO f u w F U R Hf Hu HR (evaln_eval _ _ _ Hj)).
Qed.

Theorem uwalk_sound_optimiser : forall O R, ontology_sound O -> fun_by_typing O -> typed_optimiser O (uwalk R).
Proof.
  intros O R HO HF; split; [apply uwalk_optimiser|].
  intros p q H Tp U V Hp HT.
  destruct (eval_evaln _ _ H) as [n Hn].
  exact (uwh_head_types O HF n (app_sound_all O HO n) p q (uwalk_sound_h R n n p q (le_n n) Hn) Tp U V Hp HT).
Qed.
