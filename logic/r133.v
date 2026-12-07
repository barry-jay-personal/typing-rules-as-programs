(** * r133 (2026-12-06): a proof rule as a typed constructor of Thm (r125), flat, on src_type42.
    Transitivity is the program trT = tagged[CtT2 tm_tr, trT_nm] of type Thm '* Thm -> Thm.
    The carrier is generic in the template tm (r111/r121):
      - it reads the certificates c1, c2 raw from the argument theorems (as r121);
      - it computes their propositions at run time, L = [chkS4 c1; chkS4 c2] (chkHF on sgtab);
      - it fills the template's holes, c = sub [c1;c2] (extT4 tm L), and checks
        R = chkH L (extT4 tm L) (= chkS4 c, by chk_sub);
      - the gate returns tagged[sg c, Fk thm_nm Lf] when R is a fork, and otherwise
        diverges (cdither, src_type42 divergence.v): partial correctness, never a forgery.
    The eliminator ignores the template: Thm '* Thm |-> Thm.  The carrier is pinned by
    sg_unique (r121 carrier_pinned), so soundness holds for EVERY template tm. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans department divergence.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require Import r1 r92 r97 r98 r99 r101 r103 r104 r108 r109 r110 r111 r119 r120 r121 r122 r125.
From Reflect Require r89 r91 r102.
Open Scope string_scope.

Local Notation Lo := BigStep.functions.left_of.
Local Notation Ro := BigStep.functions.right_of.
Local Notation get_s := BigStep.updates.get_s.
Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].
Local Ltac detx := repeat match goal with
  H1 : ?e ==> ?x, H2 : ?e ==> ?y |- _ =>
    tryif constr_eq x y then fail else
    (pose proof (eval_deterministic _ _ H1 _ H2) as ?E; clear H2;
     first [discriminate E | injection E as ?E; subst | subst])
  end.

Local Opaque equal chkSF4 chkHF get_par get_l get_r get_s extQ4_1 subF sg_read get_label get_tagged.

(** ** The gate: on R '* x, x when R is a fork; no value otherwise *)
Definition gate : Combination := 'triage[cdither, 'K1 cdither, 'K1 ('K1 'I)].
Definition gateP : Combination := 'S2['S2['K1 gate, 'fst], 'snd].

Lemma gateP_fork : forall a b x, gateP @ (Fk a b '* x) ==> x.
Proof.
  intros a b x. pose proof (fst_pair (Fk a b) x). pose proof (snd_pair (Fk a b) x).
  unfold gateP, gate. run.
Qed.

Local Opaque cdither.
Lemma gateP_inv : forall R x w, gateP @ (R '* x) ==> w -> isFk R = true /\ w = x.
Proof.
  intros R x w H. pose proof (fst_pair R x) as F1. pose proof (snd_pair R x) as F2.
  unfold gateP, gate in H.
  destruct R as [|u|a b]; repeat (crunch; detx);
    try match goal with H : cdither @ _ ==> _ |- _ => destruct (cdither_no_value _ _ H) end;
    split; reflexivity.
Qed.

(** ** The carrier body: argument sg tm '* (t1 '* t2); result R '* candidate theorem.
    The checker runs as chkHF on the table held as the singleton sgtab (r121): chkSF4 holds
    the table raw and is not sg_ok.  chkHF and the table are bound once ("ch", "tb"). *)
Definition gT2 : Combination := Eval cbv -[extQ4_1 chkHF subF sg_read get_r get_l get_s thm_nm sg_nm sgtab] in
  to_tree (star "a" ((star "ch" (star "tb"
   ((star "tm" (star "p" (star "q"
      ((star "c1" (star "c2"
        ((star "L"
          ((star "c"
             ((Ref "ch" @@ fk (Ref "tb") (fk (Ref "L") (Ref "c")))
              ''* (BigStep.updates.tagger_t (fk (Val thm_nm) (Val Lf))
                    @@ (BigStep.updates.tagger_t (fk (Val sg_nm)
                          (Val subF @@ fk (fk (Ref "c1") (fk (Ref "c2") (Val Lf))) (Ref "c"))) @@ Val 'K))))
           @@ (Val extQ4_1 @@ fk (Ref "tm") (Ref "L"))))
         @@ fk (Ref "ch" @@ fk (Ref "tb") (fk (Val Lf) (Ref "c1")))
               (fk (Ref "ch" @@ fk (Ref "tb") (fk (Val Lf) (Ref "c2"))) (Val Lf)))))
       @@ CVt (Ref "p") @@ CVt (Ref "q")))))
    @@ (Val sg_read @@ (Val 'fst @@ Ref "a")) @@ (Val 'fst @@ (Val 'snd @@ Ref "a")) @@ (Val 'snd @@ (Val 'snd @@ Ref "a"))))) @@ Val chkHF @@ (Val sg_read @@ (Val ('K1 sgtab) @@ Ref "a")))).

Definition thm_of (c : Combination) : Combination := 'tagged[sg c, Fk thm_nm Lf].
Definition LT (c1 c2 : Combination) : Combination := L2 (chkS4 c1) (chkS4 c2).
Definition certT (tm c1 c2 : Combination) : Combination := sub (Fk c1 (Fk c2 Lf)) (extT4 tm (LT c1 c2)).
Definition verdT (tm c1 c2 : Combination) : Combination := chkH (LT c1 c2) (extT4 tm (LT c1 c2)).

Lemma gT2_eval : forall tm c1 c2,
  gT2 @ (sg tm '* (thm_of c1 '* thm_of c2)) ==> (verdT tm c1 c2 '* thm_of (certT tm c1 c2)).
Proof.
  intros tm c1 c2. unfold verdT, certT, LT. set (L := L2 (chkS4 c1) (chkS4 c2)). set (c := extT4 tm L).
  set (v := thm_of c1 '* thm_of c2).
  pose proof (fst_pair (sg tm) v) as F1. pose proof (snd_pair (sg tm) v) as F2.
  pose proof (fst_pair (thm_of c1) (thm_of c2)) as F3.
  pose proof (snd_pair (thm_of c1) (thm_of c2)) as F4.
  unfold v in *.
  pose proof (sg_read_ok tm) as D0.
  destruct (tagged_CV c1 (Fk thm_nm Lf)) as (e1 & f1 & d1 & V1 & V2 & V3 & V4).
  destruct (tagged_CV c2 (Fk thm_nm Lf)) as (e2 & f2 & d2 & W1 & W2 & W3 & W4).
  pose proof (chkHF_ok tableT4 Lf c1) as K1. change (chkHt tableT4 Lf c1) with (chkS4 c1) in K1.
  pose proof (chkHF_ok tableT4 Lf c2) as K2. change (chkHt tableT4 Lf c2) with (chkS4 c2) in K2.
  pose proof (extQ4_1_ok tm L) as E. fold c in E.
  pose proof sgtab_read as T.
  pose proof (chkHF_ok tableT4 L c) as K. change (chkHt tableT4 L c) with (chkH L c) in K.
  pose proof (subF_ok (Fk c1 (Fk c2 Lf)) c) as S.
  unfold gT2, L, L2, thm_of, sg in *. run.
Qed.

(** ** The carrier of a template: body, then gate *)
Definition gT2g : Combination := comp gateP gT2.
Definition CtT2 (tm : Combination) : Combination := comp gT2g (pr ('K1 (sg tm)) 'I).

Lemma gT2g_ok : sg_ok gT2g = true. Proof. vm_compute. reflexivity. Qed.
Lemma CtT2_ok : forall tm, sg_ok (CtT2 tm) = true.
Proof. intros tm. unfold CtT2. rewrite (proj1 (sg_ok_comp_pr _ _)). exact gT2g_ok. Qed.

Lemma chkS4_certT : forall tm c1 c2, chkS4 (certT tm c1 c2) = verdT tm c1 c2.
Proof.
  intros tm c1 c2. unfold certT, verdT. apply chk_sub.
  intros i. destruct i as [|[|j|]|]; cbn [nthP Lo Ro LT L2]; try reflexivity; rewrite !nthP_Lf; reflexivity.
Qed.

Lemma CtT2_eval : forall tm c1 c2, isFk (verdT tm c1 c2) = true ->
  CtT2 tm @ (thm_of c1 '* thm_of c2) ==> thm_of (certT tm c1 c2).
Proof.
  intros tm c1 c2 Hf. unfold CtT2. apply CtF_eval. unfold gT2g. apply comp_iff.
  eexists; split; [apply gT2_eval|].
  destruct (verdT tm c1 c2) as [| |a b]; [discriminate|discriminate|apply gateP_fork].
Qed.

Lemma CtT2_inv : forall tm c1 c2 w, CtT2 tm @ (thm_of c1 '* thm_of c2) ==> w ->
  isFk (verdT tm c1 c2) = true /\ w = thm_of (certT tm c1 c2).
Proof.
  intros tm c1 c2 w H. unfold CtT2 in H. apply comp_iff in H as [m [Hm H]].
  apply pr_iff in Hm as [x [y [Hx [Hy ->]]]]. apply K_iff in Hx. apply I_iff in Hy. subst x y.
  unfold gT2g in H. apply comp_iff in H as [m [Hm H]].
  pose proof (eval_deterministic _ _ Hm _ (gT2_eval tm c1 c2)) as ->.
  exact (gateP_inv _ _ _ H).
Qed.

(** ** The eliminator: Thm '* Thm |-> Thm, whatever the template *)
Definition thmE2 : Combination := Eval cbv -[equal] in
  to_tree (star "n" (star "a" (star "U"
    (Val equal @@ Ref "U" @@ Val (Thm '* Thm) @@ Val (Sm Thm) @@ Val Lf)))).
Definition thmEV (U : Combination) : Combination :=
  if combination_eq_dec U (Thm '* Thm) then Sm Thm else Lf.

Local Ltac sp2 H := destruct (appl_inv _ _ _ _ H) as (? & ? & ?); clear H.
Lemma thmE2_ok : forall m a U, thmE2 @ m @r a @r U ==> thmEV U.
Proof.
  intros m a U. unfold thmEV.
  pose proof (equal_bt U (Thm '* Thm)) as E1. sp2 E1.
  destruct (combination_eq_dec U _); cbn [bt] in *; unfold thmE2 in *; run.
Qed.

Definition D_T2 (tm : Combination) : Combination := guard1 (sty (CtT2 tm)) '* thmE2.

(** ** Soundness, whatever the template, at any O declaring Thm and Sg *)
Section TSound.
Variable O : Combination.
Hypothesis HT : declares_Thm O.
Hypothesis HS : declares_Sg O.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

Lemma Thm_shape : forall v, v : Thm -> exists c, v = thm_of c.
Proof.
  intros v H. destruct (Thm_holds_O O HT v H) as [x [c [J [-> [Hx _]]]]].
  apply (sg_value O HS) in Hx. subst x. exists c. reflexivity.
Qed.

Theorem thmT2_decl_sound : forall tm nm, decl_sound O nm (D_T2 tm).
Proof.
  intros tm nm k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned O HS _ _ _ _ HC (CtT2_ok tm) Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (thmE2_ok _ _ U)) as EU.
  unfold thmEV in EU. destruct (combination_eq_dec U _) as [->|]; [|discriminate].
  injection EU as EV. subst V.
  destruct (pair_type_inv O v _ _ Hv) as [v1 [v2 [-> [Hv1 Hv2]]]].
  destruct (Thm_shape v1 Hv1) as [c1 ->]. destruct (Thm_shape v2 Hv2) as [c2 ->].
  apply evaln_eval in Hw. destruct (CtT2_inv _ _ _ _ Hw) as [Hf ->].
  apply (Thm_intro_O O HT HS). rewrite chkS4_certT. exact Hf.
Qed.

Theorem thmT2_typed : forall tm nm, O @ nm @r tp O ==> Sm (D_T2 tm) -> 'tagged[CtT2 tm, nm] : 'label[nm].
Proof. intros tm nm Hr. exact (genRF_typed O HS (CtT2 tm) thmE2 nm (CtT2_ok tm) Hr). Qed.
End TSound.

Section TTypes.
Variable O : Combination.
Theorem thmT2_type : forall tm nm, O @ nm @r tp O ==> Sm (D_T2 tm) ->
  tp O @ 'label[nm] @r (Thm '* Thm) ==> Sm Thm.
Proof.
  intros tm nm Hr. eapply tp_abs; [exact Hr|]. apply elim_of_fwd.
  pose proof (thmE2_ok nm (tp O) (Thm '* Thm)) as E. unfold thmEV in E.
  destruct (combination_eq_dec _ _) as [_|n0]; [exact E|contradiction n0; reflexivity].
Qed.
Theorem thmT2_refuses : forall tm nm U, O @ nm @r tp O ==> Sm (D_T2 tm) -> U <> Thm '* Thm ->
  tp O @ 'label[nm] @r U ==> Lf.
Proof.
  intros tm nm U Hr HU. eapply tp_abs; [exact Hr|]. apply elim_of_fwd.
  pose proof (thmE2_ok nm (tp O) U) as E. unfold thmEV in E.
  destruct (combination_eq_dec _ _) as [|_]; [contradiction|exact E].
Qed.
End TTypes.

(** ** Transitivity *)
Definition trT_nm : Combination := Nat.iter 131 Sm Lf.
Definition D_trT : Combination := D_T2 tm_tr.
Definition trT : Combination := 'tagged[CtT2 tm_tr, trT_nm].

Theorem trT_decl_sound : forall O, declares_Thm O -> declares_Sg O -> decl_sound O trT_nm D_trT.
Proof. intros O HT HS. apply (thmT2_decl_sound O HT HS). Qed.

(** What transitivity computes: on certificates of f = g and g = h, one of f = h. *)
Lemma trT_verdict : forall c1 c2 s f g h, validS s = true -> chkS4 c1 = EqJ s f g -> chkS4 c2 = EqJ s g h ->
  verdT tm_tr c1 c2 = EqJ s f h.
Proof. intros c1 c2 s f g h V E1 E2. unfold verdT, LT. rewrite E1, E2. apply T_tr, V. Qed.
Lemma trT_mismatch : forall c1 c2 s f g s2 g2 h, chkS4 c1 = EqJ s f g -> chkS4 c2 = EqJ s2 g2 h ->
  EqJ s2 g2 h <> EqJ s g h -> verdT tm_tr c1 c2 = Lf.
Proof. intros c1 c2 s f g s2 g2 h E1 E2 Hne. unfold verdT, LT. rewrite E1, E2. apply T_tr_refused, Hne. Qed.

Theorem trT_eval : forall c1 c2 s f g h, validS s = true -> chkS4 c1 = EqJ s f g -> chkS4 c2 = EqJ s g h ->
  trT @ (thm_of c1 '* thm_of c2) ==> thm_of (certT tm_tr c1 c2) /\ chkS4 (certT tm_tr c1 c2) = EqJ s f h.
Proof.
  intros c1 c2 s f g h V E1 E2. pose proof (trT_verdict _ _ _ _ _ _ V E1 E2) as E.
  rewrite chkS4_certT, E. split; [|reflexivity].
  unfold trT. apply tagged_eval. apply CtT2_eval. rewrite E. reflexivity.
Qed.
Lemma tagged_eval_inv : forall f t u v, 'tagged[f,t] @ u ==> v -> f @ u ==> v.
Proof.
  intros f t u v H. repeat (crunch; detx); eassumption.
Qed.
Theorem trT_no_value : forall c1 c2 s f g s2 g2 h w, chkS4 c1 = EqJ s f g -> chkS4 c2 = EqJ s2 g2 h ->
  EqJ s2 g2 h <> EqJ s g h -> ~ trT @ (thm_of c1 '* thm_of c2) ==> w.
Proof.
  intros c1 c2 s f g s2 g2 h w E1 E2 Hne H. unfold trT in H. apply tagged_eval_inv in H.
  destruct (CtT2_inv _ _ _ _ H) as [Hf _]. rewrite (trT_mismatch _ _ _ _ _ _ _ _ E1 E2 Hne) in Hf. discriminate.
Qed.

Section TrTypes.
Variable O : Combination.
Hypothesis Hr : O @ trT_nm @r tp O ==> Sm D_trT.
Theorem trT_typed : declares_Sg O -> infer O @ trT ==> Sm ('label[trT_nm]).
Proof. intros HS. exact (thmT2_typed O HS tm_tr trT_nm Hr). Qed.
Theorem trT_type : tp O @ 'label[trT_nm] @r (Thm '* Thm) ==> Sm Thm.
Proof. exact (thmT2_type O tm_tr trT_nm Hr). Qed.
Theorem trT_app_typed : declares_Sg O -> forall t1 t2, infer O @ t1 ==> Sm Thm -> infer O @ t2 ==> Sm Thm ->
  infer_expression O @ (trT @ (t1 '* t2)) ==> Sm Thm.
Proof.
  intros HS t1 t2 H1 H2.
  eapply ie_fork; [apply ie_stem, trT_typed, HS|apply ie_stem, pair_typed; [exact H1|exact H2]|exact trT_type].
Qed.
End TrTypes.

(** ** An ontology: Thm, Sg and the row of trT *)
Definition rows_T : list (Combination * Combination) := [(trT_nm, D_trT)].
Definition O_ThmT : Combination := alt O_Thm (rows rows_T).

Lemma rows_T_partial : forall n, exists p, rows rows_T @ n ==> p.
Proof. intros n. destruct (appl_inv _ _ _ _ (rows_spec rows_T n Lf)) as [p [Hp _]]. eexists; exact Hp. Qed.

Lemma O_ThmT_inv : forall n a D, O_ThmT @ n @r a ==> Sm D ->
  (exists r, n = Fk thm_nm r /\ D = D_Thm r) \/ (exists x, n = Fk sg_nm x /\ D = D_Sg) \/ lookup rows_T n = Some D.
Proof.
  intros n a D H. unfold O_ThmT in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - injection E as <-. destruct (O_Thm_inv _ _ _ H1) as [A|A]; [left; exact A|right; left; exact A].
  - right; right. pose proof (eval_deterministic _ _ H2 _ (rows_spec _ n _)) as E.
    destruct (lookup rows_T n); cbn [opt] in E; [injection E as ->; reflexivity|discriminate].
Qed.

Lemma O_ThmT_row : O_ThmT @ trT_nm @r tp O_ThmT ==> Sm D_trT.
Proof.
  unfold O_ThmT. apply alt_none.
  - unfold O_Thm. apply alt_none; [apply thm_entry_miss|apply sg_entry_miss]; reflexivity.
  - pose proof (rows_spec rows_T trT_nm (tp O_ThmT)) as Rr. exact Rr.
Qed.

Lemma lookup_T_fork : forall h r, lookup rows_T (Fk h r) = None.
Proof. intros h r. reflexivity. Qed.

Theorem O_ThmT_declares : declares_Thm O_ThmT /\ declares_Sg O_ThmT.
Proof.
  split.
  - intros r D. split.
    + intros H. destruct (O_ThmT_inv _ _ _ H) as [[r' [E ->]]|[[x [E _]]|E]].
      * injection E as ->. reflexivity.
      * destruct (thm_sg_names r x); exact E.
      * rewrite lookup_T_fork in E. discriminate.
    + intros ->. unfold O_ThmT. apply alt_some; [|apply rows_T_partial].
      unfold O_Thm. apply alt_some; [apply thm_entry_hit|].
      pose proof (get_par_spec sg_nm (Fk thm_nm r)) as Hp; cbn [par_of] in Hp.
      destruct (combination_eq_dec sg_nm thm_nm) as [E|_]; [vm_compute in E; discriminate E|]; cbn [opt] in Hp.
      eexists. unfold sg_entry. run.
  - intros x D. split.
    + intros H. destruct (O_ThmT_inv _ _ _ H) as [[r [E _]]|[[x' [_ ->]]|E]]; [|reflexivity|].
      * destruct (thm_sg_names r x); exact (eq_sym E).
      * rewrite lookup_T_fork in E. discriminate.
    + intros ->. unfold O_ThmT. apply alt_some; [|apply rows_T_partial].
      unfold O_Thm. apply alt_none; [apply thm_entry_miss|apply sg_entry_hit].
      cbn [par_of]. destruct (combination_eq_dec thm_nm sg_nm) as [E|_]; [vm_compute in E; discriminate E|reflexivity].
Qed.

Theorem O_ThmT_sound : ontology_sound O_ThmT.
Proof.
  destruct O_ThmT_declares as [HT HS].
  intros n D H. destruct (O_ThmT_inv _ _ _ H) as [[r [-> ->]]|[[x [-> ->]]|HL]];
    [apply thm_decl_sound|apply sg_decl_sound|].
  apply r89.lookup_In in HL. unfold rows_T in HL. cbn [In] in HL.
  destruct HL as [HL|[]]. injection HL as <- <-. exact (trT_decl_sound O_ThmT HT HS).
Qed.

(** ** Examples: plus0 = plus0 by reflexivity; x = x + 0 (r125) and it, by transitivity *)
Definition c_rf : Combination := rl 0 [sN; r102.plus0N] Lf Lf.
Definition thm_refl : Combination := thm_of c_rf.
Lemma c_rf_check : chkS4 c_rf = EqJ sN r102.plus0N r102.plus0N. Proof. vm_compute. reflexivity. Qed.

Definition c_tr : Combination := certT tm_tr r102.cert_x0' c_rf.

Theorem trans_example :
  infer O_ThmT @ thm_refl ==> Sm Thm /\
  infer_expression O_ThmT @ (trT @ (thm_x0 '* thm_refl)) ==> Sm Thm /\
  trT @ (thm_x0 '* thm_refl) ==> thm_of c_tr /\
  infer O_ThmT @ thm_of c_tr ==> Sm Thm /\ chkS4 c_tr = EqJ sN 'I r102.plus0N.
Proof.
  destruct O_ThmT_declares as [HT HS].
  destruct (trT_eval r102.cert_x0' c_rf sN 'I r102.plus0N r102.plus0N eq_refl cert_x0_check4 c_rf_check)
    as [E C].
  assert (H1 : infer O_ThmT @ thm_refl ==> Sm Thm)
    by (apply (Thm_intro_O O_ThmT HT HS); rewrite c_rf_check; reflexivity).
  assert (H0 : infer O_ThmT @ thm_x0 ==> Sm Thm)
    by (apply (Thm_intro_O O_ThmT HT HS); rewrite cert_x0_check4; reflexivity).
  split; [exact H1|split; [exact (trT_app_typed O_ThmT O_ThmT_row HS _ _ H0 H1)|]].
  split; [exact E|split; [|exact C]].
  apply (Thm_intro_O O_ThmT HT HS). unfold c_tr. rewrite C. reflexivity.
Qed.

(** Transitivity applied to x = x + 0 twice: the middle terms differ (x + 0 and x); no value. *)
Theorem trans_mismatch_example : forall w, ~ trT @ (thm_x0 '* thm_x0) ==> w.
Proof.
  intros w. apply (trT_no_value _ _ sN 'I r102.plus0N sN 'I r102.plus0N w cert_x0_check4 cert_x0_check4).
  intros X. vm_compute in X. discriminate X.
Qed.

From Stdlib Require Import NArith.
Eval vm_compute in [r99.nsize gT2; r99.nsize gateP; r99.nsize (CtT2 tm_tr); r99.nsize thmE2; r99.nsize (CtF2 tm_tr); r99.nsize (geF2 tm_tr)].

Definition r133_results := (gateP_fork, gateP_inv, gT2_eval, CtT2_ok, chkS4_certT, CtT2_eval, CtT2_inv, thmE2_ok,
  thmT2_decl_sound, thmT2_typed, thmT2_type, thmT2_refuses,
  (trT_decl_sound, trT_verdict, trT_mismatch, trT_eval, trT_no_value, trT_typed, trT_type, trT_app_typed),
  (O_ThmT_declares, O_ThmT_sound, O_ThmT_row, c_rf_check, trans_example, trans_mismatch_example)).
Print Assumptions r133_results.
