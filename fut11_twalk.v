(** * Futamura probe 11, part I: TMIX extended to the pair and unfold rules.

    Barry (2026-11-24): "yes, extend TMIX to pair and unfold".
    [TWALK R] is [WALK R] restricted by the three conditions of TMIX
    (fut_tmix.v).  [twalk_head_types]: if [TWALK R h h'], [h : H] and
    [H # U ==> Sm R'], then [h' : H'] with [H' # U ==> Sm R'].  As for
    static applications, the pair and unfold rules need no condition of
    their own: the type application [H # U] visits [c @ s] and
    [b @ Z b], so soundness types their values. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates self_typing
  paper_ontology fut_mix fut_mix_sound3 fut_tmix fut5_mix fut6_mix fut7_opt fut9_typed.
From BigStep Require Import fut11_walk fut11_sound3.
Set Default Proof Using "Type".

Section TW.
Variable O : Combination.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).
Local Notation "F # U" := (tp O @ F @r U) (at level 45, left associativity).

(** ** Inversion tactics for trees of known shape *)

Ltac infinv1 := match goal with H : infer O @ ?t ==> Sm ?T |- _ =>
  first [ is_var t; fail 1
        | let E := fresh in
          pose proof (eval_deterministic _ _ H _ (concrete_is_self_typed O t ltac:(vm_compute; reflexivity))) as E;
          injection E as E; subst; clear H
        | apply infer_inv in H; inversion H; subst; clear H ] end.

Ltac tpinv1 := match goal with H : tp O @ ?F @r ?U ==> Sm ?R |- _ =>
  first [ is_var F; fail 1 | apply tp_inv in H; inversion H; subst; clear H; unfold app in * ] end.

Lemma tp_I_inv : forall W V, 'I # W ==> Sm V -> V = W.
Proof.
  intros W V H; apply tp_inv in H; inversion H; subst; unfold app in *.
  repeat match goal with H : tp O @ 'K @r _ ==> Sm _ |- _ => apply (tp_stem_inv O) in H; destruct H as [_ ?]; subst end.
  match goal with H : tp O @ ('K1 _) @r _ ==> Sm _ |- _ => apply (tp_K1_inv O) in H; subst; reflexivity end.
Qed.

(** ** Values and type applications of trees of known shape *)

Lemma val_S2_inv : forall g f T, 'S2[g,f] : T -> tag_of ('S2[g,f]) = None ->
  exists G F, T = 'S2[G,F] /\ g : G /\ f : F.
Proof.
  intros g f T H Ht; apply infer_inv in H; inversion H; subst.
  - cbn in Ht; discriminate Ht.
  - match goal with H1 : infer O @ Sm g ==> Sm ?U1 |- _ =>
      apply infer_inv in H1; inversion H1; subst end.
    do 2 eexists; split; [reflexivity|split; eassumption].
Qed.

Lemma val_conc : forall t T, t : T -> concreteb t = true -> T = t.
Proof.
  intros t T H Hc; pose proof (eval_deterministic _ _ H _ (concrete_is_self_typed O t Hc)) as E.
  injection E; auto.
Qed.

Lemma val_S1_inv : forall y T, 'S1 y : T -> exists Y, T = 'S1 Y /\ y : Y.
Proof.
  intros y T H; apply infer_inv in H; inversion H; subst.
  match goal with H1 : infer O @ Sm y ==> Sm ?U1 |- _ => apply infer_inv in H1; inversion H1; subst end.
  eexists; split; [reflexivity|eassumption].
Qed.

Lemma bz_tp_inv : forall Y Q, bz # Y ==> Sm Q -> Q = 'wait[self_apply, Y].
Proof.
  intros Y Q H. cbv [wait1] in H.
  do 30 (try tpinv1). reflexivity.
Qed.

Lemma tp_S2_inv' : forall G F U R, 'S2[G,F] # U ==> Sm R -> label_of ('S2[G,F]) = None ->
  exists V W, G # U ==> Sm V /\ F # U ==> Sm W /\ V # W ==> Sm R.
Proof. intros G F U R H HL; exact (tp_S2_inv O G F U R HL H). Qed.

Hypothesis HO : ontology_sound O.

(** ** The pair rule *)

Lemma pair_Ps : forall c s d w, c @ s ==> d -> Pm O d w -> Ps O ('K1 ('S2['I,'K1 c])) (pairv s) w.
Proof using HO.
  intros c s d w Hd IH G' F' U V W R Hg Hf HV HW HR _.
  destruct (type_K1_inv O _ _ Hg) as [A [-> HA]].
  pose proof (tp_K1_inv O _ _ _ HV) as ->.
  destruct (val_S2_inv _ _ _ HA eq_refl) as [GI [FC [-> [HI HKc]]]].
  rewrite (val_conc _ _ HI eq_refl) in *.
  destruct (type_K1_inv O _ _ HKc) as [C [-> Hc]].
  unfold pairv in Hf.
  destruct (val_S2_inv _ _ _ Hf eq_refl) as [G0 [F0 [-> [HG0 HF0]]]].
  rewrite (val_conc _ _ HF0 eq_refl) in *.
  destruct (type_K1_inv O _ _ HG0) as [X [-> HX]].
  destruct (val_S1_inv _ _ HX) as [Y0 [-> HY0]].
  destruct (val_S2_inv _ _ _ HY0 eq_refl) as [GI2 [FS [-> [HI2 HKs]]]].
  rewrite (val_conc _ _ HI2 eq_refl) in *.
  destruct (type_K1_inv O _ _ HKs) as [S [-> Hs]].
  destruct (tp_S2_inv' _ _ _ _ HW eq_refl) as [V0 [W0 [H1 [H2 H3]]]].
  apply (tp_K1_inv O) in H1; subst V0.
  apply (tp_stem_inv O) in H2; destruct H2 as [_ ->].
  apply (tp_stem_inv O) in H3; destruct H3 as [_ ->].
  destruct (tp_S2_inv' _ _ _ _ HR eq_refl) as [V1 [W1 [H4 [H5 H6]]]].
  apply tp_I_inv in H4; subst V1. apply (tp_K1_inv O) in H5; subst W1.
  destruct (tp_S2_inv' _ _ _ _ H6 eq_refl) as [V2 [W2 [H7 [H8 H9]]]].
  apply (tp_K1_inv O) in H8; subst W2.
  destruct (tp_S2_inv' _ _ _ _ H7 eq_refl) as [V3 [W3 [H10 [H11 H12]]]].
  apply tp_I_inv in H10; subst V3. apply (tp_K1_inv O) in H11; subst W3.
  exact (IH V2 U R (tp_sound O HO c s d C S V2 Hc Hs H12 Hd) H9).
Qed.

(** ** The unfold rule *)

Lemma unfold_Ps : forall b s c w, b @ Z b ==> c -> Ps O ('K1 c) (pairv s) w -> Ps O ('K1 (Z b)) (pairv s) w.
Proof using HO.
  intros b s c w Hc IH G' F' U V W R Hg Hf HV HW HR _.
  destruct (type_K1_inv O _ _ Hg) as [ZT [-> HZ]].
  pose proof (tp_K1_inv O _ _ _ HV) as ->.
  pose proof HZ as HZ0. unfold Z in HZ.
  destruct (val_S2_inv _ _ _ HZ eq_refl) as [X1 [I1 [-> [HX1 HI1]]]].
  rewrite (val_conc _ _ HI1 eq_refl) in *.
  destruct (val_S2_inv _ _ _ HX1 eq_refl) as [KSA [KY [-> [HSA HY]]]].
  rewrite (val_conc _ _ HSA eq_refl) in *.
  destruct (type_K1_inv O _ _ HY) as [YT [-> HYT]].
  destruct (val_S2_inv _ _ _ HYT eq_refl) as [KB [BZ [-> [HKB HBZ]]]].
  rewrite (val_conc _ _ HBZ eq_refl) in *.
  destruct (type_K1_inv O _ _ HKB) as [B [-> Hb]].
  destruct (tp_S2_inv' _ _ _ _ HR eq_refl) as [V1 [W1 [H1 [H2 H3]]]].
  apply tp_I_inv in H2; subst W1.
  destruct (tp_S2_inv' _ _ _ _ H1 eq_refl) as [V2 [W2 [H4 [H5 H6]]]].
  apply (tp_K1_inv O) in H4; subst V2. apply (tp_K1_inv O) in H5; subst W2.
  unfold self_apply in H6.
  destruct (tp_S2_inv' _ _ _ _ H6 eq_refl) as [V3 [W3 [H7 [H8 H9]]]].
  apply tp_I_inv in H7; apply tp_I_inv in H8; subst V3 W3.
  destruct (tp_S2_inv' _ _ _ _ H9 eq_refl) as [V4 [W4 [H10 [H11 H12]]]].
  apply (tp_K1_inv O) in H10; subst V4.
  apply bz_tp_inv in H11; subst W4.
  pose proof (tp_sound O HO b (Z b) c B _ V1 Hb HZ0 H12 Hc) as HcT.
  apply (IH ('K1 V1) F' U V1 W R); [|exact Hf|apply tp_K1_fwd|exact HW|exact H3|intros ->; reflexivity].
  apply infer_fork; [reflexivity|apply infer_leaf|exact HcT|reflexivity].
Qed.

End TW.

(** ** The restriction *)

Section Restriction.
Variable O : Combination.
Variable Rs : rules.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).
Local Notation "F # U" := (tp O @ F @r U) (at level 45, left associativity).

Inductive TWALK : Combination -> Combination -> Prop :=
| TW_leaf : TWALK Lf Lf
| TW_stem : forall u, TWALK (Sm u) (Sm u)
| TW_k1 : forall y, TWALK (Fk Lf y) (Fk Lf y)
| TW_tri : forall f0 f1 y f1' y', TWALK f1 f1' -> TWALK y y' ->
    (exists H', 'triage[f0,f1',y'] : H') ->
    (forall X1 X1', Fk f0 f1 : X1 -> Fk f0 f1' : X1' -> reservedb X1 = false -> reservedb X1' = false) ->
    TWALK ('triage[f0,f1,y]) ('triage[f0,f1',y'])
| TW_S : forall g f g' f' w, TWALK g g' -> TWALK f f' -> TSW g' f' w ->
    (reservedb ('S2[g,f]) = false -> w = 'S2[g',f'] -> reservedb w = false) ->
    TWALK ('S2[g,f]) w
with TSW : Combination -> Combination -> Combination -> Prop :=
| TSW_no : forall g f, k1_of g = Lf -> TSW g f ('S2[g,f])
| TSW_static : forall a b c, r_static Rs = true -> a <> self_apply -> a @ b ==> c -> TSW ('K1 a) ('K1 b) ('K1 c)
| TSW_k1res : forall a b, r_static Rs = false \/ a = self_apply -> TSW ('K1 a) ('K1 b) ('S2['K1 a, 'K1 b])
| TSW_eta : forall a a', r_eta Rs = true -> TWALK a a' -> TSW ('K1 a) 'I a'
| TSW_pair : forall c s d w, r_pair Rs = true -> c @ s ==> d -> TWALK d w ->
    TSW ('K1 ('S2['I,'K1 c])) (pairv s) w
| TSW_unfold : forall b s c w, r_unfold Rs = true -> b @ Z b ==> c -> TSW ('K1 c) (pairv s) w ->
    TSW ('K1 (Z b)) (pairv s) w
| TSW_other : forall a f, k1_of f = Lf -> (f = 'I -> r_eta Rs = false) ->
    (forall c s, a = 'S2['I,'K1 c] -> f = pairv s -> r_pair Rs = false) ->
    (forall b s, a = Z b -> f = pairv s -> r_unfold Rs = false) -> TSW ('K1 a) f ('S2['K1 a, f]).

Scheme TWALK_ind2 := Induction for TWALK Sort Prop
with TSW_ind2 := Induction for TSW Sort Prop.

Lemma TWALK_WALK : forall v w, TWALK v w -> WALK Rs v w.
Proof.
  apply (TWALK_ind2 (fun v w _ => WALK Rs v w) (fun g f w _ => SIMPW Rs g f w)); intros;
    try (econstructor; eassumption).
Qed.

Lemma WALK_det : forall v w1 w2, WALK Rs v w1 -> WALK Rs v w2 -> w1 = w2.
Proof.
  intros v w1 w2 H1 H2.
  exact (eval_deterministic _ _ (branch_statrec_complete _ _ _ H1) _ (branch_statrec_complete _ _ _ H2)).
Qed.

Lemma WALK_tag : forall c n, WALK Rs ('tagged[c,n]) ('tagged[c,n]).
Proof.
  intros c n. eapply W_S; [apply W_k1| |].
  - eapply W_S; [apply W_stem|apply W_k1|apply SW_no; reflexivity].
  - apply SW_other; [reflexivity|discriminate|intros c' s _ E; discriminate E|intros b s _ E; discriminate E].
Qed.

Hypothesis HO : ontology_sound O.

Theorem twalk_head_types : forall h h', TWALK h h' -> Pm O h h'.
Proof using HO.
  apply (TWALK_ind2 (fun h h' _ => Pm O h h') (fun g f w _ => Ps O g f w)).
  - intros H U R Hh HR; eauto.
  - intros u H U R Hh HR; eauto.
  - intros y H U R Hh HR; eauto.
  - (* triage *)
    intros f0 f1 y f1' y' T1 IH1 T2 IH2 [H' Hout] Hres H U R Hh HR.
    apply infer_inv in Hh; inversion Hh as [| | |a b X1 F2 Ht Ha Hb HL]; subst.
    assert (Hpre : exists F0 F1, X1 = Fk F0 F1 /\ f0 : F0 /\ f1 : F1 /\ reservedb (Fk F0 F1) = false).
    { destruct (tag_of (Fk f0 f1)) as [[c n]|] eqn:Etg.
      - apply tag_of_some in Etg; rewrite Etg in Ha. apply infer_inv in Ha; inversion Ha; subst.
        + apply tp_inv in HR; inversion HR; subst; unfold reservedb in *; cbn in *; discriminate.
        + match goal with E : tag_of _ = None |- _ => cbn in E; discriminate end.
      - apply infer_inv in Ha as Ha2; inversion Ha2; subst; [cbn in Etg; discriminate|].
        do 2 eexists; split; [reflexivity|split; [eassumption|split; [eassumption|]]].
        apply tp_inv in HR; inversion HR; subst; assumption. }
    destruct Hpre as [F0 [F1 [-> [H0 [H1 Hr]]]]].
    apply infer_inv in Hout as Hout'; inversion Hout' as [| | |a b X1' F2' Ht' Ha' Hb' HL']; subst.
    pose proof (Hres _ _ Ha Ha' Hr) as Hr'.
    assert (Hf1' : exists F1', X1' = Fk F0 F1' /\ f1' : F1').
    { apply infer_inv in Ha' as Ha2; inversion Ha2; subst; [unfold reservedb in Hr'; cbn in Hr'; discriminate|].
      match goal with H0' : infer O @ f0 ==> Sm ?A0, H1' : infer O @ f1' ==> Sm ?A1 |- _ =>
        pose proof (eval_deterministic _ _ H0' _ H0) as E0; inversion E0; subst; exists A1; split; [reflexivity|assumption] end. }
    destruct Hf1' as [F1' [-> Hf1t]].
    exists ('triage[F0,F1',F2']); split; [exact Hout|].
    destruct (tp_partial_typed O f1' F1' Hf1t) as [p1 Hp1].
    destruct (tp_partial_typed O y' F2' Hb') as [p2 Hp2].
    apply tp_inv in HR; inversion HR; subst.
    + eapply tp_tri_leaf_g; eassumption.
    + unfold app in *. destruct (IH1 F1 _ _ H1 ltac:(eassumption)) as [F1'' [Hx Happ]].
      pose proof (eval_deterministic _ _ Hx _ Hf1t) as E; inversion E; subst.
      eapply tp_tri_stem_g; eassumption.
    + unfold app in *. destruct (IH2 F2 _ _ Hb ltac:(eassumption)) as [F2'' [Hx Happ]].
      pose proof (eval_deterministic _ _ Hx _ Hb') as E; inversion E; subst.
      eapply tp_tri_fork_g; eassumption.
  - (* S2 *)
    intros g f g' f' w Tg IHg Tf IHf Ts IHs Hres H U R Hh HR.
    destruct (tag_of ('S2[g,f])) as [[c n]|] eqn:Etg.
    + apply tag_of_some in Etg; inversion Etg; subst.
      pose proof (WALK_det _ _ _ (TWALK_WALK _ _ (TW_S _ _ _ _ _ Tg Tf Ts Hres)) (WALK_tag c n)) as ->.
      eauto.
    + pose proof (reserved_typed_untagged O _ _ Hh Etg) as Hr0.
      apply infer_inv in Hh; inversion Hh as [| | |a b X1 F Ht Ha Hb HL]; subst; [cbn in Etg; discriminate|].
      apply infer_inv in Ha; inversion Ha as [|u G Hg| |]; subst.
      assert (HLo : label_of ('S2[G,F]) = None)
        by (rewrite label_pair_of in HL; destruct (label_of _); [discriminate|reflexivity]).
      destruct (tp_S2_inv O G F U R HLo HR) as [V [W [HV [HW HVW]]]].
      destruct (IHg G U V Hg HV) as [G' [Hg' HV']].
      destruct (IHf F U W Hb HW) as [F' [Hf' HW']].
      exact (IHs G' F' U V W R Hg' Hf' HV' HW' HVW (Hres Hr0)).
  - intros g f _; apply Ps_S2.
  - (* static *)
    intros a b c _ Ha Hab G' F' U V W R Hg Hf HV HW HR _.
    destruct (type_K1_inv O a G' Hg) as [A [-> HA]].
    destruct (type_K1_inv O b F' Hf) as [B [-> HB]].
    pose proof (tp_K1_inv O _ _ _ HV) as ->; pose proof (tp_K1_inv O _ _ _ HW) as ->.
    pose proof (tp_sound O HO a b c A B R HA HB HR Hab) as Hc.
    exists ('K1 R); split; [apply infer_fork; [reflexivity|apply infer_leaf|exact Hc|reflexivity]|apply tp_K1_fwd].
  - intros a b _; apply Ps_S2.
  - (* eta *)
    intros a a' _ Ta IHa G' F' U V W R Hg Hf HV HW HR _.
    destruct (type_K1_inv O a G' Hg) as [A [-> HA]].
    pose proof (tp_K1_inv O _ _ _ HV) as ->.
    pose proof (eval_deterministic _ _ Hf _ (I_self_typed O)) as E; inversion E; subst F'.
    pose proof (eval_deterministic _ _ HW _ (app_I O U)) as E2; inversion E2; subst W.
    exact (IHa A U R HA HR).
  - (* pair *)
    intros c s d w _ Hd _ IH; exact (pair_Ps O HO c s d w Hd IH).
  - (* unfold *)
    intros b s c w _ Hc _ IH; exact (unfold_Ps O HO b s c w Hc IH).
  - intros a f _ _ _ _; apply Ps_S2.
Qed.

(** ** Rewrites within TWALK are typed *)

Theorem twalk_app_typed_rewrite : app_typed_rewrite O TWALK.
Proof using HO.
  intros p q Hm; split; [exact (branch_statrec_ext _ _ _ (TWALK_WALK _ _ Hm))|].
  intros Tp U V Hp HT; exact (twalk_head_types p q Hm Tp U V Hp HT).
Qed.

End Restriction.

(** ** Members of Optimise built from walks *)

From BigStep Require Import fut11_carrier fut11_ontology fut11_opt fut11_typed.

(** A member [opt_by o] is a typed optimiser if [o] is an optimiser whose
    rewrites of untagged programs lie in [TWALK]. *)
Theorem opt_by_twalk_typed_optimiser : forall o Rs, optimiser o ->
  (forall p q, tag_of p = None -> o @ p ==> q -> TWALK optimise_ontology Rs p q) ->
  typed_optimiser optimise_ontology (opt_by o).
Proof.
  intros o Rs Ho H; apply opt_by_typed_optimiser; [exact Ho|].
  intros p q Hp Hq.
  exact (proj2 (twalk_app_typed_rewrite optimise_ontology Rs optimise_ontology_sound p q (H p q Hp Hq))).
Qed.

(** For the constructors: each rewrite of an untagged program within the
    restriction keeps every type application. *)
Theorem opt_branch_statrec_app_typed : forall Rs p q, tag_of p = None -> TWALK optimise_ontology Rs p q ->
  opt_branch_statrec Rs @ p ==> q /\ app_typed optimise_ontology p q.
Proof.
  intros Rs p q Hp Hm; split.
  - apply opt_by_untagged; [exact Hp|apply branch_statrec_complete; exact (TWALK_WALK optimise_ontology Rs _ _ Hm)].
  - exact (proj2 (twalk_app_typed_rewrite optimise_ontology Rs optimise_ontology_sound p q Hm)).
Qed.
