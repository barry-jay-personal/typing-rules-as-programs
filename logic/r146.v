(** * r146 (2026-12-07): propositions as types with atoms that have content.
    logic_typing.v types every derivation at [fun_ontology], where atoms are
    undeclared.  Here an atom P_i denotes the proof type Pf[J i] (r143), and
    every derivation gives an expression typed in the combined ontology of r141,
    whose value has the same type and realizes its proposition. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates data_types lists sums department lists_rt queries self_typing array_family paper_ontology fun_ontology logic_paper logic_typing.
From Reflect Require Import r98 r120 r141 r143.
Open Scope string_scope.
Set Default Proof Using "Type".

Local Opaque equal decode_p get_l get_r get_s get_par is_concrete isK.
Local Notation CO := combined_ontology.
Local Notation FO := fun_ontology.

Lemma CO_mkfun : forall r, concreteb r = true -> CO @ Fk mkfun_nm r @r tp CO ==> Sm (mk_D r (tp CO)).
Proof.
  intros r Hr; apply via_FO; [reflexivity|]. unfold FO; apply rows_f_miss; [reflexivity|].
  apply alt_none; [apply PO_fam_miss_fun; right; reflexivity|].
  unfold fam_fun; apply alt_none; [apply fun_entry_miss, par_of_other; discriminate|].
  apply alt_some; [apply mkfun_entry_hit, Hr|unfold no_rows; eexists; evaluate].
Qed.
Lemma CO_mksum : forall r, concreteb r = true -> CO @ Fk mksum_nm r @r tp CO ==> Sm (D_mksum r).
Proof.
  intros r Hr; apply via_FO; [reflexivity|]. unfold FO; apply rows_f_miss; [reflexivity|].
  apply alt_some; [|apply fam_fun_partial]. unfold PO_fam; apply alt_some; [|apply arr_fam_partial]. unfold P_fam.
  apply alt_none; [apply L_fam_miss_fk; discriminate|].
  apply alt_none; [apply query_entry_miss, par_of_other; discriminate|].
  apply alt_none; [apply opt_entry_miss, par_of_other; discriminate|].
  apply alt_none; [apply mkq_entry_miss, par_of_other; discriminate|].
  apply sum_fam_mksum, Hr.
Qed.

Section Ctors.
Variables A B : Combination.

Lemma type_app_mk_fun_CO : forall C, tp CO @ C @r A ==> Sm B -> tp CO @ MkFun A B @r C ==> Sm (Fun A B).
Proof.
  intros C H; eapply tp_abs; [apply CO_mkfun, (code_pair_concrete A B)|].
  apply elim_of_fwd, ctor_elim_fwd, fun_guard_hit, H.
Qed.

Lemma infer_mk_fun_CO : infer CO @ mk_fun A B ==> Sm (MkFun A B).
Proof.
  eapply infer_tag; [ |apply CO_mkfun, (code_pair_concrete A B)|].
  - apply concrete_is_self_typed; rewrite concreteb_tagger; apply name_concrete; [reflexivity|reflexivity|exact (code_pair_concrete A B)].
  - eapply app2; [apply guard_of_pair|]. pose proof (guard1_spec ('tagger[fun_tag (code A) (code B)]) ('tagger[fun_tag (code A) (code B)])) as G.
    destruct combination_eq_dec; [exact G|contradiction].
Qed.

Lemma type_app_mk_sum_CO : forall C, C = 'S2['fst, 'K1 A] \/ C = 'S2['snd, 'K1 B] ->
  tp CO @ MkSum A B @r C ==> Sm (Sum A B).
Proof.
  intros C H; eapply tp_abs; [apply CO_mksum, (code_pair_concrete A B)|].
  apply elim_of_fwd, ctor_elim_fwd, sg_hit, H.
Qed.

Lemma infer_mk_sum_CO : infer CO @ mk_sum A B ==> Sm (MkSum A B).
Proof.
  eapply infer_tag; [ |apply CO_mksum, (code_pair_concrete A B)|].
  - apply concrete_is_self_typed; rewrite concreteb_tagger; apply name_concrete; [reflexivity|reflexivity|exact (code_pair_concrete A B)].
  - eapply app2; [apply guard_of_pair|]. pose proof (guard1_spec ('tagger[Fk sum_nm (Fk (code A) (code B))]) ('tagger[Fk sum_nm (Fk (code A) (code B))])) as G.
    destruct combination_eq_dec; [exact G|contradiction].
Qed.

Lemma type_app_Fun_CO : tp CO @ Fun A B @r A ==> Sm B.
Proof. eapply tp_abs; [apply CO_fun|apply elim_of_fwd, fun_elim_hit]. Qed.
End Ctors.

Ltac buildC := first
  [ eassumption
  | apply infer_leaf
  | (apply infer_stem; buildC)
  | apply infer_mk_fun_CO
  | apply infer_mk_sum_CO
  | (apply concrete_is_self_typed; vm_compute; reflexivity)
  | (eapply infer_fork; [reflexivity|buildC|buildC|first [reflexivity|lp_false]]) ].

Ltac tpsC := repeat first
  [ eassumption
  | (apply type_app_Fun_CO; assumption)
  | (apply type_app_Sum; [apply CO_sum| |])
  | apply type_app_mk_fun_CO
  | (apply type_app_mk_sum_CO; first [left; reflexivity|right; reflexivity])
  | apply tp_K1_fwd
  | (eapply tp_S2_fwd; [first [reflexivity|lo_none]| | |])
  | (apply tp_stem; first [reflexivity|lp_false])
  | apply tp_leaf_fwd
  | apply app_I ].

Section Axioms.
Variables A B C : Combination.
Lemma infer_ax_fst_CO : infer CO @ ax_fst A B ==> Sm (Fun (A '* B) A).
Proof. unfold ax_fst; eapply infer_lam_CO; [apply concrete_is_self_typed; reflexivity|tpsC]. Qed.
Lemma infer_ax_snd_CO : infer CO @ ax_snd A B ==> Sm (Fun (A '* B) B).
Proof. unfold ax_snd; eapply infer_lam_CO; [apply concrete_is_self_typed; reflexivity|tpsC]. Qed.
Lemma infer_ax_K_CO : infer CO @ ax_K A B ==> Sm (Fun A (Fun B A)).
Proof. unfold ax_K, axK_body; eapply infer_lam_CO; [buildC|tpsC]. Qed.
Lemma infer_ax_S_CO : infer CO @ ax_S A B C ==> Sm (Fun (Fun A (Fun B C)) (Fun (Fun A B) (Fun A C))).
Proof. unfold ax_S, axS_body; eapply infer_lam_CO; [buildC|tpsC]. Qed.
Lemma infer_ax_pair_CO : infer CO @ ax_pair A B ==> Sm (Fun A (Fun B (A '* B))).
Proof. unfold ax_pair, axpair_body; eapply infer_lam_CO; [buildC|tpsC]. Qed.
Lemma infer_ax_left_CO : infer CO @ ax_left A B ==> Sm (Fun A (Sum A B)).
Proof. unfold ax_left, axleft_body; eapply infer_lam_CO; [buildC|tpsC]. Qed.
Lemma infer_ax_right_CO : infer CO @ ax_right A B ==> Sm (Fun B (Sum A B)).
Proof. unfold ax_right, axright_body; eapply infer_lam_CO; [buildC|tpsC]. Qed.
Lemma infer_ax_case_CO : infer CO @ ax_case A B C ==> Sm (Fun (Fun A C) (Fun (Fun B C) (Fun (Sum A B) C))).
Proof. unfold ax_case, axcase_body; eapply infer_lam_CO; [buildC|tpsC]. Qed.
End Axioms.

Lemma infer_absurd_CO : forall A, infer CO @ BigStep.fun_ontology.absurd A ==> Sm (Fun Empty A).
Proof.
  intros A; unfold BigStep.fun_ontology.absurd, lam, Fun.
  eapply infer_tag; [ |apply CO_fun|].
  - apply concrete_is_self_typed; unfold swap; cbn; rewrite (code_concrete A).
    destruct (code A) as [| |[| |] m] eqn:E; try reflexivity; exfalso; exact (code_not_K1 A m E).
  - eapply app2; [apply guard_of_pair|apply fun_guard_hit].
    unfold swap; eapply tp_S2_fwd; [reflexivity|apply app_I|apply tp_K1_fwd|].
    eapply tp_abs; [apply CO_static; reflexivity|apply elim_of_fwd, empty_elim_eval].
Qed.

Section Interp.
Variable J : nat -> Combination.

Lemma derivation_typed_realizesP : forall p, derivable p ->
  exists e v, infer_expression CO @ e ==> Sm (denoteP J p) /\ e ==> v /\ realizesP J p v.
Proof.
  intros p D; induction D.
  - exists (Sm (ax_K (denoteP J p) (denoteP J q))); eexists; split; [apply ie_stem, infer_ax_K_CO|split; [apply eval_val|apply realizesP_K]].
  - exists (Sm (ax_S (denoteP J p) (denoteP J q) (denoteP J r))); eexists; split; [apply ie_stem, infer_ax_S_CO|split; [apply eval_val|apply realizesP_S]].
  - exists (Sm (ax_pair (denoteP J p) (denoteP J q))); eexists; split; [apply ie_stem, infer_ax_pair_CO|split; [apply eval_val|apply realizesP_pair]].
  - exists (Sm (ax_fst (denoteP J p) (denoteP J q))); eexists; split; [apply ie_stem, infer_ax_fst_CO|split; [apply eval_val|apply realizesP_fst]].
  - exists (Sm (ax_snd (denoteP J p) (denoteP J q))); eexists; split; [apply ie_stem, infer_ax_snd_CO|split; [apply eval_val|apply realizesP_snd]].
  - exists (Sm (ax_left (denoteP J p) (denoteP J q))); eexists; split; [apply ie_stem, infer_ax_left_CO|split; [apply eval_val|apply realizesP_left]].
  - exists (Sm (ax_right (denoteP J p) (denoteP J q))); eexists; split; [apply ie_stem, infer_ax_right_CO|split; [apply eval_val|apply realizesP_right]].
  - exists (Sm (ax_case (denoteP J p) (denoteP J q) (denoteP J r))); eexists; split; [apply ie_stem, infer_ax_case_CO|split; [apply eval_val|apply realizesP_case]].
  - exists (Sm Lf), Lf; split; [apply ie_stem, infer_leaf|split; [apply eval_val|reflexivity]].
  - exists (Sm (BigStep.fun_ontology.absurd (denoteP J p))); eexists; split; [apply ie_stem, infer_absurd_CO|split; [apply eval_val|intros u []]].
  - destruct IHD1 as [e1 [f [T1 [He1 Hf]]]]; destruct IHD2 as [e2 [a [T2 [He2 Ha]]]].
    destruct (Hf a Ha) as [w [Hw Hwr]].
    exists (Fk e1 e2), w; split; [|split; [eapply eval_pair; eassumption|exact Hwr]].
    eapply ie_fork; [exact T1|exact T2|apply type_app_Fun_CO].
Qed.

(** Every derivation, with atoms denoting proof types, gives a typed expression
    of the combined ontology that evaluates to a realizer of its proposition. *)
Theorem derivation_evaluates_CO : forall p, derivable p ->
  exists e v, infer_expression CO @ e ==> Sm (denoteP J p) /\ e ==> v /\
    infer CO @ v ==> Sm (denoteP J p) /\ realizesP J p v.
Proof.
  intros p D; destruct (derivation_typed_realizesP p D) as [e [v [He [Hv Hr]]]].
  exists e, v; repeat split; try assumption.
  destruct combined_ontology_typing_sound as [_ P]; exact (P e v _ Hv He).
Qed.
End Interp.

Print Assumptions derivation_evaluates_CO.
