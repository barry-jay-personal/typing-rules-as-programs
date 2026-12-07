(** * r141 (2026-12-07): the combined ontology, on src_type42.
    combined_ontology = alt PFP fun_ontology, where PFP declares the proof types
    (Pf, Sg) and the rules of proof_ontology6 (nat and bool come from fun_ontology).
    Type application is unchanged: this is one more ontology.
    - combined_ontology_sound, combined_ontology_declares (declares_PO6).
    - Section 13 programs at proof types: conj_swap at Pf J1, Pf J2.
    - modus ponens as a function: mp_with c : Pf[p=T] -> Pf[q=T], for c : Pf[imp p q = T]. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates data_types lists sums department lists_rt queries self_typing array_family glam gen_none paper_ontology fun_ontology logic_paper logic_typing.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require r85 r89 r91 r99 r100 r102.
From Reflect Require Import r1 r92 r97 r98 r101 r103 r104 r108 r109 r110 r111 r115 r116 r119 r120 r121 r122 r123.
Open Scope string_scope.

Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].
Local Opaque equal chkSF4 chkHF get_par get_l get_r extQ4_1 subF sg_read get_label get_tagged.

Local Notation FO := fun_ontology.

Definition rows_PF : list (Combination * Combination) :=
  [(symF_nm, D_symF); (trF_nm, D_trF); (preF_nm, D_preF); (indNF_nm, D_indNF);
   (bcF_nm, D_bcF); (andIF_nm, D_andIF); (mpF_nm, D_mpF); (allTF_nm, D_allTF);
   (rule0F_nm, D_rule0F); (rule1F_nm, D_rule1F); (rule2F_nm, D_rule2F)].
Definition PFP : Combination := alt O_Pf (rows rows_PF).
Definition combined_ontology : Combination := alt PFP FO.
Local Notation CO := combined_ontology.

(** ** The proof part *)
Definition miss_ok (n : Combination) : bool :=
  match par_of pf_nm n, par_of sg_nm n, lookup rows_PF n with None, None, None => true | _, _, _ => false end.

Lemma miss_ok_spec : forall n, miss_ok n = true ->
  par_of pf_nm n = None /\ par_of sg_nm n = None /\ lookup rows_PF n = None.
Proof.
  intros n H; unfold miss_ok in H.
  destruct (par_of pf_nm n), (par_of sg_nm n), (lookup rows_PF n); try discriminate H; auto.
Qed.

Lemma PFP_miss : forall n a, miss_ok n = true -> PFP @ n @r a ==> Lf.
Proof.
  intros n a H. destruct (miss_ok_spec n H) as (H1 & H2 & H3). unfold PFP.
  apply alt_none; [unfold O_Pf; apply alt_none; [apply pf_entry_miss, H1|apply sg_entry_miss, H2]|].
  pose proof (rows_spec rows_PF n a) as R. rewrite H3 in R. exact R.
Qed.

Lemma rows_PF_partial : forall n, exists p, rows rows_PF @ n ==> p.
Proof. intros n. destruct (appl_inv _ _ _ _ (rows_spec rows_PF n Lf)) as [p [Hp _]]. eexists; exact Hp. Qed.

Lemma lookup_PF_fork : forall h r, lookup rows_PF (Fk h r) = None.
Proof. intros h r. reflexivity. Qed.

Lemma PFP_inv : forall n a D, PFP @ n @r a ==> Sm D ->
  (exists r, n = Fk pf_nm r /\ D = D_Pf r) \/ (exists x, n = Fk sg_nm x /\ D = D_Sg) \/ lookup rows_PF n = Some D.
Proof.
  intros n a D H. unfold PFP in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - injection E as <-. destruct (O_Pf_inv _ _ _ H1) as [A|A]; [left; exact A|right; left; exact A].
  - right; right. pose proof (eval_deterministic _ _ H2 _ (rows_spec _ n _)) as E.
    destruct (lookup rows_PF n); cbn [opt] in E; [injection E as ->; reflexivity|discriminate].
Qed.

Lemma PFP_Pf : forall r a, PFP @ Fk pf_nm r @r a ==> Sm (D_Pf r).
Proof.
  intros r a. unfold PFP. apply alt_some; [|apply rows_PF_partial].
  unfold O_Pf. apply alt_some; [apply pf_entry_hit|].
  pose proof (get_par_spec sg_nm (Fk pf_nm r)) as Hp; cbn [par_of] in Hp.
  destruct (combination_eq_dec sg_nm pf_nm) as [E|_]; [vm_compute in E; discriminate E|]; cbn [opt] in Hp.
  eexists. unfold sg_entry. run.
Qed.

Lemma PFP_Sg : forall x a, PFP @ Fk sg_nm x @r a ==> Sm D_Sg.
Proof.
  intros x a. unfold PFP. apply alt_some; [|apply rows_PF_partial].
  unfold O_Pf. apply alt_none; [apply pf_entry_miss|apply sg_entry_hit].
  cbn [par_of]. destruct (combination_eq_dec pf_nm sg_nm) as [E|_]; [vm_compute in E; discriminate E|reflexivity].
Qed.

Lemma PFP_row : forall n D a, lookup rows_PF n = Some D -> PFP @ n @r a ==> Sm D.
Proof.
  intros n D a H. pose proof (r89.lookup_In _ _ _ H) as HI. unfold PFP. apply alt_none.
  - unfold O_Pf. unfold rows_PF in HI. cbn [In] in HI.
    repeat (destruct HI as [HI|HI]; [injection HI as <- _; apply alt_none;
      [apply pf_entry_miss; reflexivity|apply sg_entry_miss; reflexivity]|]); contradiction.
  - pose proof (rows_spec rows_PF n a) as R. rewrite H in R. exact R.
Qed.

(** ** The function part, at any type application *)
Lemma FO_partial : forall n, exists p, FO @ n ==> p.
Proof.
  intros n. destruct (F_fam_partial n) as [p Hp].
  destruct (rows_f_head FO_rows F_fam n p Hp) as [r [Hr _]]. exists r; exact Hr.
Qed.

Lemma via_FO : forall n a v, miss_ok n = true -> FO @ n @r a ==> v -> CO @ n @r a ==> v.
Proof. intros n a v H1 H2. unfold combined_ontology. apply alt_none; [apply PFP_miss, H1|exact H2]. Qed.

Lemma P_rows_miss : forall n D, lookup P_rows n = Some D -> miss_ok n = true.
Proof.
  intros n D H. apply r89.lookup_In in H.
  assert (K : forallb (fun kv => miss_ok (fst kv)) P_rows = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in K. exact (K _ H).
Qed.

Lemma CO_static : forall n D, lookup P_rows n = Some D -> CO @ n @r tp CO ==> Sm D.
Proof.
  intros n D H; apply via_FO; [exact (P_rows_miss _ _ H)|].
  destruct (F_fam_partial n) as [p Hp]; unfold FO; eapply rows_f_hit; [eassumption|].
  unfold FO_rows, PO_rows; rewrite !lookup_app, H; reflexivity.
Qed.

Lemma CO_update : CO @ update_nm @r tp CO ==> Sm (D_upd update_nm (tp CO)).
Proof.
  apply via_FO; [reflexivity|]. unfold FO; apply rows_f_miss; [reflexivity|].
  apply alt_some; [apply alt_some; [apply P_fam_update|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Lemma CO_list : forall r, CO @ list_tag r @r tp CO ==> Sm (D_list r).
Proof.
  intros r; apply via_FO; [reflexivity|]. unfold FO; apply rows_f_miss; [reflexivity|].
  apply alt_some; [apply alt_some; [apply P_fam_list|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Lemma CO_query : forall r, concreteb r = true -> CO @ query_tag r @r tp CO ==> Sm (D_query r (tp CO)).
Proof.
  intros r Hr; apply via_FO; [reflexivity|]. unfold FO; apply rows_f_miss; [reflexivity|].
  apply alt_some; [apply alt_some; [apply P_fam_query; exact Hr|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Lemma CO_sum : forall r, CO @ Fk sum_nm r @r tp CO ==> Sm (D_sum r).
Proof.
  intros r; apply via_FO; [reflexivity|]. unfold FO; apply rows_f_miss; [reflexivity|].
  apply alt_some; [apply alt_some; [apply P_fam_sum|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Lemma CO_opt : forall r, CO @ opt_tag r @r tp CO ==> Sm (D_opt r).
Proof.
  intros r; apply via_FO; [reflexivity|]. unfold FO; apply rows_f_miss; [reflexivity|].
  apply alt_some; [apply alt_some; [apply P_fam_opt|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Lemma CO_array : forall r, CO @ Fk array_nm r @r tp CO ==> Sm (D_array r).
Proof.
  intros r; apply via_FO; [reflexivity|]. unfold FO; apply rows_f_miss; [reflexivity|].
  apply alt_some; [|apply fam_fun_partial]. unfold PO_fam.
  apply alt_none; [apply P_fam_miss_array|].
  unfold arr_fam; apply alt_some; [apply array_entry_hit|]. unfold no_rows; eexists; evaluate.
Qed.

Lemma CO_fun : forall r, CO @ Fk fun_nm r @r tp CO ==> Sm (fun_D r (tp CO)).
Proof.
  intros r; apply via_FO; [reflexivity|]. unfold FO; apply rows_f_miss; [reflexivity|].
  apply alt_none; [apply PO_fam_miss_fun; left; reflexivity|].
  unfold fam_fun; apply alt_some; [apply fun_entry_hit|].
  apply alt_partial. pose proof (get_par_spec mkfun_nm (Fk fun_nm r)) as Hp; cbn [par_of] in Hp.
  destruct (combination_eq_dec mkfun_nm fun_nm) as [E|]; [discriminate|]; cbn [opt] in Hp.
  Local Transparent get_par is_concrete. unfold mkfun_entry; eexists; ev2.
Qed.
Local Opaque get_par is_concrete.

(** ** Declarations *)
Lemma CO_inv : forall n a D, CO @ n @r a ==> Sm D ->
  PFP @ n @r a ==> Sm D \/ (PFP @ n @r a ==> Lf /\ FO @ n @r a ==> Sm D).
Proof.
  intros n a D H. unfold combined_ontology in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - left. injection E as <-. exact H1.
  - right. split; assumption.
Qed.

Lemma CO_Pf_Sg : declares_Pf CO /\ declares_Sg CO.
Proof.
  split.
  - intros r D. split.
    + intros H. destruct (CO_inv _ _ _ H) as [H1|[H1 _]].
      * destruct (PFP_inv _ _ _ H1) as [[r' [E ->]]|[[x [E _]]|E]].
        -- injection E as ->. reflexivity.
        -- destruct (pf_sg_names r x); exact E.
        -- rewrite lookup_PF_fork in E. discriminate.
      * pose proof (eval_deterministic _ _ H1 _ (PFP_Pf r (tp CO))) as E. discriminate E.
    + intros ->. unfold combined_ontology at 1. apply alt_some; [apply PFP_Pf|apply FO_partial].
  - intros x D. split.
    + intros H. destruct (CO_inv _ _ _ H) as [H1|[H1 _]].
      * destruct (PFP_inv _ _ _ H1) as [[r [E _]]|[[x' [_ ->]]|E]]; [|reflexivity|].
        -- destruct (pf_sg_names r x); exact (eq_sym E).
        -- rewrite lookup_PF_fork in E. discriminate.
      * pose proof (eval_deterministic _ _ H1 _ (PFP_Sg x (tp CO))) as E. discriminate E.
    + intros ->. unfold combined_ontology at 1. apply alt_some; [apply PFP_Sg|apply FO_partial].
Qed.

Lemma CO_row : forall n D, lookup rows_PF n = Some D -> CO @ n @r tp CO ==> Sm D.
Proof. intros n D H. unfold combined_ontology at 1. apply alt_some; [apply PFP_row, H|apply FO_partial]. Qed.

Theorem combined_ontology_declares : declares_PO6 CO.
Proof.
  destruct CO_Pf_Sg as [HP HS].
  split; [exact HP|split; [exact HS|]].
  repeat split; apply CO_row; reflexivity.
Qed.

(** ** Soundness *)
Theorem combined_ontology_sound : ontology_sound CO.
Proof.
  destruct CO_Pf_Sg as [HP HS].
  intros n D H. destruct (CO_inv _ _ _ H) as [H1|[_ H2]].
  - destruct (PFP_inv n _ D H1) as [[r [-> ->]]|[[x [-> ->]]|HL]];
      [apply pf_decl_sound|apply sg_decl_sound|].
    destruct (generatorsF_sound CO HP HS) as (Gs & Gt & Gp & Gn & Gb & Ga & Gm).
    destruct (rulesF_sound CO HP HS) as (R0 & R1 & R2).
    apply r89.lookup_In in HL. unfold rows_PF in HL. cbn [In] in HL.
    repeat (destruct HL as [HL|HL]; [injection HL as <- <-|]); [..|contradiction].
    + exact Gs.
    + exact Gt.
    + exact Gp.
    + exact Gn.
    + exact Gb.
    + exact Ga.
    + exact Gm.
    + apply (allTF_decl_sound CO HS).
    + exact R0.
    + exact R1.
    + exact R2.
  - destruct (rows_f_inv _ _ _ _ _ H2) as [[D' [HL E]]|[_ HF]].
    + inversion E; subst. unfold FO_rows, PO_rows in HL; rewrite !lookup_app in HL.
      destruct (lookup P_rows n) as [D0|] eqn:HL0.
      * inversion HL; subst. apply (paper_parts_sound CO CO_static CO_update CO_list CO_query CO_sum); left; exact HL0.
      * cbn [lookup] in HL; destruct (combination_eq_dec gen_prepend_nm n) as [<-|Hn].
        -- inversion HL; subst. apply gpre_decl_sound, CO_array.
        -- destruct (combination_eq_dec gen_empty_nm n) as [<-|Hn2].
           ++ inversion HL; subst. apply gemp_decl_sound, CO_array.
           ++ destruct (combination_eq_dec gen_none_nm n) as [<-|Hn3].
              ** inversion HL; subst. apply gen_none_decl_sound, CO_opt.
              ** destruct (combination_eq_dec gen_lam_nm n) as [<-|Hn4]; [|discriminate HL].
                 inversion HL; subst. apply glam_decl_sound, CO_fun.
    + unfold F_fam in HF.
      destruct (alt_inv _ _ _ _ _ HF) as [[D' [H1 E]]|[[H1 H3]|[x [y [_ E]]]]]; [|..|discriminate].
      * inversion E; subst. unfold PO_fam in H1.
        destruct (alt_inv _ _ _ _ _ H1) as [[D2 [H3 E']]|[[H3 H4]|[x [y [_ E']]]]]; [|..|discriminate].
        -- inversion E'; subst. apply (paper_parts_sound CO CO_static CO_update CO_list CO_query CO_sum); right; exact H3.
        -- destruct (arr_fam_inv _ _ _ H4) as [r [-> ->]]. apply array_decl_sound.
      * destruct (fam_fun_inv _ _ _ H3) as [[r [-> ->]]|[r [-> [Hc ->]]]].
        -- apply decl_sound_by_typing_values, fun_decl_sound_by_typing.
        -- eapply ctor_decl_sound; [cbn; exact Hc|apply CO_fun|apply guard_of_pair].
Qed.

Corollary combined_ontology_typing_sound : typing_sound CO.
Proof. apply evaluation_preserves_typing, combined_ontology_sound. Qed.

Theorem combined_ontology_instance : ontology_sound CO /\ declares_PO6 CO.
Proof. exact (conj combined_ontology_sound combined_ontology_declares). Qed.

(** ** Function types over proof types *)
Theorem infer_lam_CO : forall f F A B, infer CO @ f ==> Sm F -> tp CO @ F @r A ==> Sm B ->
  infer CO @ lam f A B ==> Sm (Fun A B).
Proof.
  intros f F A B Hf HF; eapply infer_tag; [exact Hf|apply CO_fun|].
  eapply app2; [apply guard_of_pair|apply fun_guard_hit; exact HF].
Qed.

(** Section 13's conjunction swap, at two proof types. *)
Definition J1 : Combination := ThmJ sB P1.
Definition J2 : Combination := ThmJ sB r108.P2.
Theorem conj_swap_proofs : infer CO @ conj_swap (Pf J1) (Pf J2) ==> Sm (Fun (Pf J1 '* Pf J2) (Pf J2 '* Pf J1)).
Proof. apply (runp_sound 60); vm_done. Qed.

(** Modus ponens as a function: given a proof c of imp p q = T, a function from proofs of p = T to proofs of q = T. *)
Definition mp_body (c : Combination) : Combination := Eval cbn -[mpF_prf] in to_tree
  (star "x" (Val mpF_prf @@ (Ref "x" ''* Val c))).
Definition mp_with (s p q c : Combination) : Combination := lam (mp_body c) (Pf (ThmJ s p)) (Pf (ThmJ s q)).

Lemma mpF_typed_CO : infer CO @ mpF_prf ==> Sm ('label[mpF_nm]).
Proof. destruct CO_Pf_Sg as [_ HS]. exact (genF2_typed CO HS _ _ (CO_row mpF_nm D_mpF eq_refl)). Qed.

Theorem mp_with_typed : forall s p q c, validS s = true -> infer CO @ c ==> Sm (Pf (ThmJ s (impP p q))) ->
  infer CO @ mp_with s p q c ==> Sm (Fun (Pf (ThmJ s p)) (Pf (ThmJ s q))).
Proof.
  intros s p q c V Hc. unfold mp_with, mp_body. eapply infer_lam_CO.
  - repeat first [ exact mpF_typed_CO | exact Hc | apply infer_leaf | apply infer_stem
                 | (eapply infer_fork; [reflexivity| | |]) | lp_false | reflexivity ].
  - repeat first [ exact (mpF_type CO (CO_row mpF_nm D_mpF eq_refl) s p q V)
                 | apply tp_K1_fwd
                 | (eapply tp_S2_fwd; [first [reflexivity|lo_none]| | |])
                 | (apply tp_stem; first [reflexivity|lp_false])
                 | apply tp_leaf_fwd | apply app_I ].
Qed.

(** The example: P1 and P1 => Q1 at sort B (r108); the function maps the proof of P1 to the proof of Q1. *)
Theorem mp_with_example : infer CO @ mp_with sB P1 Q1 p_P2F ==> Sm (Fun (Pf (ThmJ sB P1)) (Pf (ThmJ sB Q1))) /\
  mp_with sB P1 Q1 p_P2F @ p_P1F ==> p_Q1F /\ infer CO @ p_Q1F ==> Sm (Pf (ThmJ sB Q1)).
Proof.
  destruct CO_Pf_Sg as [HP HS]. split; [|split].
  - apply mp_with_typed; [reflexivity|]. apply (Pf_intro_O CO HP HS); [exact cP2_check4|reflexivity].
  - unfold mp_with, mp_body. apply lam_eval. evaluate. all: try exact mpF_eval.
  - exact (p_Q1F_typed_any CO HP HS).
Qed.

(** Every value of a proof type proves its proposition, in the combined ontology too. *)
Corollary combined_Pf_logically_sound : forall v J, infer CO @ v ==> Sm (Pf J) -> holdsJ J /\ validJ J = true.
Proof. intros v J H. exact (Pf_logically_sound CO (proj1 CO_Pf_Sg) v J H). Qed.

Print Assumptions combined_ontology_instance.
Print Assumptions conj_swap_proofs.
Print Assumptions mp_with_typed.
Print Assumptions mp_with_example.
