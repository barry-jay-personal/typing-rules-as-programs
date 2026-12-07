(** * Futamura probe 11, part J2: the checked bwalk.

    Barry (2026-11-24): "yes, build the checked bwalk".
    [cwalk O R] is [branch_statrec R] with the conditions of [TWALK] tested as it
    goes, falling back to the original node when a test fails:
    - a tag is returned as it is;
    - at a fork [S2[g,f]], the result [w] is kept only if it is not
      reserved, else the node is returned as it is;
    - at a triage, the rewritten triage is kept only if it has a type
      [Fk X1 F2] (by [infer O]) with [X1] not reserved, else the triage
      is returned as it is.
    Its specification [CW] is [TWALK] with a constructor [CW_keep] for the
    fall-backs.  [cw_head_types], [cw_ext]: every rewrite in [CW] keeps
    every result and every type application. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates self_typing
  paper_ontology fut_mix fut_mix_sound3 fut_tmix fut5_mix fut6_mix fut7_opt fut9_typed.
From BigStep Require Import fut11_walk fut11_sound3 fut11_twalk.
Open Scope string_scope.
Set Default Proof Using "Type".

(** ** The programs *)

(** [chkT @ r] is [K] when [r = Sm (Fk X1 X2)] with [X1] not reserved, else [KI]. *)
Definition chkT : Combination := Eval cbn -[resv] in to_tree
  (star "r" (''triage[Val 'KI,
     star "T" (''triage[Val 'KI, star "u" (Val 'KI),
                star "X1" (star "X2" (''triage[Val 'K, star "u" (Val 'KI), star "a" (star "b" (Val 'KI))]
                                         @@ (op resv @@ Ref "X1")))] @@ Ref "T"),
     star "a" (star "b" (Val 'KI))] @@ Ref "r")).

Definition okT (r : Combination) : bool :=
  match r with Sm (Fk X1 _) => negb (reservedb X1) | _ => false end.

(** The fork handler: [sc rec g y] is [w = sp rec g y] if [w] is not reserved, else [S2[g,y]]. *)
Definition scN (sp : Combination) : Combination := Eval cbn -[resv] in to_tree
  (star "rec" (star "g" (star "y"
    ((star "w" (''triage[Ref "w", star "u" (mkS (Ref "g") (Ref "y")),
                         star "u1" (star "u2" (mkS (Ref "g") (Ref "y")))] @@ (op resv @@ Ref "w")))
     @@ (op sp @@ Ref "rec" @@ Ref "g" @@ Ref "y"))))).

(** The triage handler: [tc rec f0 f1 y] is [t = tri2 rec f0 f1 y] if [okT (infer t)], else [triage[f0,f1,y]]. *)
Definition tcN (inf : Combination) : Combination := Eval cbn -[chkT tri2] in to_tree
  (star "rec" (star "f0" (star "f1" (star "y"
    ((star "t" (op chkT @@ (op inf @@ Ref "t") @@ Ref "t" @@ ''triage[Ref "f0", Ref "f1", Ref "y"]))
     @@ (op tri2 @@ Ref "rec" @@ Ref "f0" @@ Ref "f1" @@ Ref "y")))))).

Definition cwbN (sc tc : Combination) : Combination := Eval cbn -[get_tagged] in to_tree
  (star "rec" (star "v"
    (''triage[star "x2"
                (''triage[Val Lf,
                          star "u" (Val Lf @@ Ref "u"),
                          star "x" (star "y"
                            (''triage[''K @@ Ref "y",
                                      star "g" (op sc @@ Ref "rec" @@ Ref "g" @@ Ref "y"),
                                      star "f0" (star "f1" (op tc @@ Ref "rec" @@ Ref "f0" @@ Ref "f1" @@ Ref "y"))]
                               @@ Ref "x"))]
                   @@ Ref "x2"),
              star "p" (star "x2" (Ref "x2")),
              Val ('K1 ('K1 ('K1 Lf)))]
       @@ (op get_tagged @@ Ref "v") @@ Ref "v"))).

Definition scR (R : rules) : Combination := scN (simp2R R).
Definition tcO (O : Combination) : Combination := tcN (infer O).
Definition cwb (O : Combination) (R : rules) : Combination := cwbN (scR R) (tcO O).

(** The checked bwalk. *)
Definition cwalk (O : Combination) (R : rules) : Combination := Z (cwb O R).

(** ** The specification *)

Section Spec.
Variable O : Combination.
Variable Rs : rules.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).
Local Notation "F # U" := (tp O @ F @r U) (at level 45, left associativity).

Inductive CW : Combination -> Combination -> Prop :=
| CW_keep : forall v, CW v v
| CW_tri : forall f0 f1 y f1' y', CW f1 f1' -> CW y y' ->
    (exists H', 'triage[f0,f1',y'] : H') ->
    (forall X1 X1', Fk f0 f1 : X1 -> Fk f0 f1' : X1' -> reservedb X1 = false -> reservedb X1' = false) ->
    CW ('triage[f0,f1,y]) ('triage[f0,f1',y'])
| CW_S : forall g f g' f' w, tag_of ('S2[g,f]) = None -> CW g g' -> CW f f' -> CSW g' f' w ->
    reservedb w = false -> CW ('S2[g,f]) w
with CSW : Combination -> Combination -> Combination -> Prop :=
| CSW_no : forall g f, k1_of g = Lf -> CSW g f ('S2[g,f])
| CSW_static : forall a b c, r_static Rs = true -> a <> self_apply -> a @ b ==> c -> CSW ('K1 a) ('K1 b) ('K1 c)
| CSW_k1res : forall a b, r_static Rs = false \/ a = self_apply -> CSW ('K1 a) ('K1 b) ('S2['K1 a, 'K1 b])
| CSW_eta : forall a a', r_eta Rs = true -> CW a a' -> CSW ('K1 a) 'I a'
| CSW_pair : forall c s d w, r_pair Rs = true -> c @ s ==> d -> CW d w ->
    CSW ('K1 ('S2['I,'K1 c])) (pairv s) w
| CSW_unfold : forall b s c w, r_unfold Rs = true -> b @ Z b ==> c -> CW ('S2['K1 c, pairv s]) w ->
    CSW ('K1 (Z b)) (pairv s) w
| CSW_other : forall a f, k1_of f = Lf -> (f = 'I -> r_eta Rs = false) ->
    (forall c s, a = 'S2['I,'K1 c] -> f = pairv s -> r_pair Rs = false) ->
    (forall b s, a = Z b -> f = pairv s -> r_unfold Rs = false) -> CSW ('K1 a) f ('S2['K1 a, f]).

Scheme CW_ind2 := Induction for CW Sort Prop
with CSW_ind2 := Induction for CSW Sort Prop.

(** ** Every rewrite in CW keeps every result *)

Theorem cw_ext : forall v w, CW v w -> same_apps v w.
Proof.
  apply (CW_ind2 (fun v w _ => same_apps v w) (fun g f w _ => same_apps ('S2[g,f]) w)).
  - intros v d x; tauto.
  - intros f0 f1 y f1' y' _ H1 _ H2 _ _ d x; split; intros H; inv_out H; try constructor;
      try (apply H1; assumption);
      match goal with H : eval (Fk (Fk _ _) _) _ |- _ => inv_out H end;
      eapply eval_appl; try (apply H2; eassumption); eassumption.
  - intros g f g' f' w _ _ Hg _ Hf _ Hs _ d x. rewrite <- (Hs d x). apply same_apps_S2; assumption.
  - intros g f _ d x; tauto.
  - intros a b c _ _ Hab d x; split; intros H.
    + inv_out H. match goal with H : eval (Fk (Fk _ _) _) _ |- _ =>
        destruct (eval_pair_inv _ _ _ H) as [p [q [Hp [Hq Hx]]]] end.
      inv_out Hp; inv_out Hq. pose proof (eval_deterministic _ _ Hx _ Hab) as ->; constructor.
    + inv_out H. apply eval_s. eapply eval_appl; [apply eval_k|]. eapply eval_appr; [apply eval_k|exact Hab].
  - intros a b _ d x; tauto.
  - intros a a' _ _ Ha d x; rewrite <- (Ha d x); split; intros H.
    + inv_out H. match goal with H : eval (Fk (Fk _ _) _) _ |- _ =>
        destruct (eval_pair_inv _ _ _ H) as [p [q [Hp [Hq Hx]]]] end.
      inv_out Hp. pose proof (eval_deterministic _ _ Hq _ (I_eval d)) as ->; exact Hx.
    + apply eval_s. eapply eval_appl; [apply eval_k|]. eapply eval_appr; [apply I_eval|exact H].
  - intros c s d w _ Hd _ Hw x v. rewrite (pair_rule_apps c s d x v Hd). apply Hw.
  - intros b s c w _ Hc _ Hw x v. rewrite (zpair_apps b s c x v Hc). apply Hw.
  - intros a f _ _ _ _ d x; tauto.
Qed.

(** ** Every rewrite in CW keeps every type application *)

Hypothesis HO : ontology_sound O.

Lemma unfold_Ps' : forall b s c w, b @ Z b ==> c -> Pm O ('S2['K1 c, pairv s]) w -> Ps O ('K1 (Z b)) (pairv s) w.
Proof using HO.
  intros b s c w Hc IH G' F' U V W R Hg Hf HV HW HR _.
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
  pose proof (tp_sound O HO b (Z b) c B _ V1 Hb HZ0 H12 Hc) as HcT.
  assert (Hk : 'K1 c : 'K1 V1) by (apply infer_fork; [reflexivity|apply infer_leaf|exact HcT|reflexivity]).
  destruct (S2_typed O ('K1 c) (pairv s) ('K1 V1) F' eq_refl Hk Hf) as [Ht HL].
  apply (IH _ U R Ht).
  exact (tp_S2_fwd O _ _ U V1 W R HL (tp_K1_fwd O V1 U) HW H3).
Qed.

Theorem cw_head_types : forall h h', CW h h' -> Pm O h h'.
Proof using HO.
  apply (CW_ind2 (fun h h' _ => Pm O h h') (fun g f w _ => Ps O g f w)).
  - intros v H U R Hh HR; eauto.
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
    intros g f g' f' w Etg Tg IHg Tf IHf Ts IHs Hrw H U R Hh HR.
    apply infer_inv in Hh; inversion Hh as [| | |a b X1 F Ht Ha Hb HL]; subst; [cbn in Etg; discriminate|].
    apply infer_inv in Ha; inversion Ha as [|u G Hg| |]; subst.
    assert (HLo : label_of ('S2[G,F]) = None)
      by (rewrite label_pair_of in HL; destruct (label_of _); [discriminate|reflexivity]).
    destruct (tp_S2_inv O G F U R HLo HR) as [V [W [HV [HW HVW]]]].
    destruct (IHg G U V Hg HV) as [G' [Hg' HV']].
    destruct (IHf F U W Hb HW) as [F' [Hf' HW']].
    exact (IHs G' F' U V W R Hg' Hf' HV' HW' HVW (fun _ => Hrw)).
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
  - intros c s d w _ Hd _ IH; exact (pair_Ps O HO c s d w Hd IH).
  - intros b s c w _ Hc _ IH; exact (unfold_Ps' b s c w Hc IH).
  - intros a f _ _ _ _; apply Ps_S2.
Qed.

Theorem cw_app_typed_rewrite : app_typed_rewrite O CW.
Proof using HO.
  intros p q Hm; split; [exact (cw_ext p q Hm)|].
  intros Tp U V Hp HT; exact (cw_head_types p q Hm Tp U V Hp HT).
Qed.

End Spec.
