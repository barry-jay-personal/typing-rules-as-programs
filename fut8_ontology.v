(** * Futamura probe 8, part 2: the abstract type Optimisation.

    [Optimisation = label[optim_nm]], with [Optimisation # U ==> Sm U] for
    every [U] (the eliminator of Update, [upd_elim]).  The rule for all
    [U] was chosen over a rule only at function types because it reuses
    the Update eliminator unchanged and asks nothing of [U]; a member acts
    as the identity outside function-typed tags, so at a function type it
    gives [Optimisation # (U --> V) ==> U --> V] as a special case.

    The guard admits one carrier type, [wait[opt_body, a]], where [a] is
    the type application the family entry receives (so [a = tp O] in the
    ontology [O]).  The carrier [wait[opt_body, tp O]] is concrete, so it
    is its own type.  On a tag [tagged[c, Fk fun_nm r]] it computes
    [c' = mix3 @ c] and returns [tagged[c', Fk fun_nm r]] when [c'] is
    concrete and the guard of the function family admits [c'] (that is,
    [c' # A ==> Sm B], computed by [fg_prog] with the received [tp O]);
    otherwise, and on every other value, it returns its argument.  The
    check is what makes the declaration sound: by the crux (fut8_crux.v),
    membership of a function type reads the carrier's type.

    [optim_ontology = rows_f FO_rows (alt optim_entry F_fam)]: the
    Optimisation entry first, then the families of [fun_ontology].  It is
    sound by values ([optim_ontology_sound]). *)

From Stdlib Require Import String List Bool Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates data_types lists
  department lists_rt queries self_typing sums glam array_family gen_none paper_ontology fun_ontology
  fut_mix fut6_mix fut6_sound2.
Open Scope string_scope.
Set Default Proof Using "Type".

(** ** The carrier program *)

Local Opaque equal decode_p get_l get_r get_s get_par is_concrete isK get_tagged mix3 fg_prog.

(** [opt_fn @ a @ r @ c @ n @ x2]: with [c2 = mix3 @ c], the tag
    [tagged[c2, n]] if [c2] is concrete and [fg_prog @ r @ a @ c2 ==> K],
    else [x2]. *)
Definition opt_fn : Combination := Eval cbn -[mix3 is_concrete isK fg_prog] in to_tree
  (star "a" (star "r" (star "c" (star "n" (star "x2"
    (star "c2" (op is_concrete @@ Ref "c2" @@ (op isK @@ (op fg_prog @@ Ref "r" @@ Ref "a" @@ Ref "c2")) @@ Val 'KI
                  @@ (tagger_t (Ref "n") @@ Ref "c2") @@ Ref "x2")
     @@ (op mix3 @@ Ref "c"))))))).

(** [opt_tagp @ a @ c @ n @ x2]: if [n = Fk fun_nm r] then
    [opt_fn @ a @ r @ c @ n @ x2] else [x2]. *)
Definition opt_tagp : Combination := Eval cbn -[get_par opt_fn fun_nm] in to_tree
  (star "a" (star "c" (star "n" (star "x2"
    (''triage[Ref "x2",
              star "r" (op opt_fn @@ Ref "a" @@ Ref "r" @@ Ref "c" @@ Ref "n" @@ Ref "x2"),
              Val ('K1 ('K1 ('K1 Lf)))]
       @@ (op (get_par fun_nm) @@ Ref "n")))))).

(** [opt_body @ a @ x]: at a tag [tagged[c,n]], [opt_tagp @ a @ c @ n @ x];
    elsewhere [x]. *)
Definition opt_body : Combination := Eval cbn -[get_tagged get_l get_r opt_tagp] in to_tree
  (star "a" (star "x"
    (''triage[star "x2" (Ref "x2"),
              star "p" (star "x2" (op opt_tagp @@ Ref "a" @@ (op get_l @@ Ref "p") @@ (op get_r @@ Ref "p") @@ Ref "x2")),
              Val ('K1 ('K1 ('K1 Lf)))]
       @@ (op get_tagged @@ Ref "x") @@ Ref "x"))).

(** ** Evaluation of the carrier *)

Lemma opt_fn_partial : forall a, exists p, opt_fn @ a ==> p.
Proof. intros a; unfold opt_fn; eexists; evaluate. Qed.

Lemma opt_fn_inv : forall a r c n x2 w, opt_fn @ a @r r @r c @r n @r x2 ==> w ->
  exists c2 g, mix3 @ c ==> c2 /\ fg_prog @ r @r a @r c2 ==> g /\
    w = (if concreteb c2 && is_Kb g then 'tagged[c2, n] else x2).
Proof.
  intros a r c n x2 w H; unfold opt_fn in H; crunch.
  match goal with H1 : mix3 @ c ==> ?c2, H2 : fg_prog @ r ==> ?g1 |- _ => exists c2 end.
  repeat match goal with H : is_concrete @ ?x ==> _ |- _ =>
    let E := fresh in pose proof (is_concrete_spec x) as E; dedup end.
  repeat match goal with H : isK @ ?x ==> _ |- _ =>
    let E := fresh in pose proof (isK_spec x) as E; dedup end.
  eexists; split; [eassumption|split; [eapply eval_appl; [eapply eval_appl; eassumption|eassumption]|]].
  destruct (concreteb _); [destruct (is_Kb _)|]; cbn [bt andb] in *; crunch; reflexivity.
Qed.

Lemma opt_fn_fwd : forall a r c n x2 c2 g, mix3 @ c ==> c2 -> fg_prog @ r @r a @r c2 ==> g ->
  opt_fn @ a @r r @r c @r n @r x2 ==> (if concreteb c2 && is_Kb g then 'tagged[c2, n] else x2).
Proof.
  intros a r c n x2 c2 g Hm Hg; unfold opt_fn.
  pose proof (is_concrete_spec c2) as Hc; pose proof (isK_spec g) as Hk.
  destruct (appl_inv _ _ _ _ Hg) as [g1 [Hg1 Hg2]]; destruct (app2_inv _ _ _ _ Hg1) as [g0 [Hg0 Hg3]].
  destruct (concreteb c2); [destruct (is_Kb g)|]; cbn [bt andb] in *; ev2.
Qed.

Lemma opt_tagp_partial : forall a, exists p, opt_tagp @ a ==> p.
Proof. intros a; destruct (opt_fn_partial a) as [pf Hpf]; unfold opt_tagp; eexists; ev2. Qed.

Lemma opt_tagp_inv : forall a c n x2 w, opt_tagp @ a @r c @r n @r x2 ==> w ->
  w = x2 \/ exists r, n = Fk fun_nm r /\ opt_fn @ a @r r @r c @r n @r x2 ==> w.
Proof.
  intros a c n x2 w H; unfold opt_tagp in H.
  pose proof (get_par_spec fun_nm n) as Hp.
  destruct (par_of fun_nm n) as [r|] eqn:E; cbn [opt] in Hp; crunch;
    first [left; reflexivity
          | right; eexists; split; [apply par_of_some; eassumption|];
            repeat (eapply eval_appl; [|eassumption]); eassumption].
Qed.

Lemma opt_tagp_fwd_fun : forall a c r x2 w, opt_fn @ a @r r @r c @r Fk fun_nm r @r x2 ==> w ->
  opt_tagp @ a @r c @r Fk fun_nm r @r x2 ==> w.
Proof.
  intros a c r x2 w H; unfold opt_tagp.
  pose proof (get_par_spec fun_nm (Fk fun_nm r)) as Hp; cbn [par_of] in Hp.
  destruct (combination_eq_dec fun_nm fun_nm) as [_|]; [|congruence]; cbn [opt] in Hp.
  destruct (appl_inv _ _ _ _ H) as [q1 [Hq1 H1]]; destruct (appl_inv _ _ _ _ Hq1) as [q2 [Hq2 H2]].
  destruct (appl_inv _ _ _ _ Hq2) as [q3 [Hq3 H3]]; destruct (app2_inv _ _ _ _ Hq3) as [q4 [Hq4 H4]].
  ev2.
Qed.

Lemma opt_body_inv : forall a x w, opt_body @ a @r x ==> w ->
  w = x \/ exists c r, x = 'tagged[c, Fk fun_nm r] /\ opt_fn @ a @r r @r c @r Fk fun_nm r @r x ==> w.
Proof.
  intros a x w H; unfold opt_body in H.
  pose proof (get_tagged_spec x) as HG.
  destruct (tag_of x) as [[c n]|] eqn:E.
  - apply tag_of_some in E; subst x.
    pose proof (get_l_fk c n) as Hl; pose proof (get_r_fk c n) as Hr.
    crunch.
    match goal with H1 : opt_tagp @ a ==> ?q, H7 : _ @ 'tagged[?c0, ?n0] ==> w |- _ =>
      assert (Ht : opt_tagp @ a @r c0 @r n0 @r 'tagged[c0,n0] ==> w) by
        (repeat (eapply eval_appl; [|eassumption]); eassumption) end.
    destruct (opt_tagp_inv _ _ _ _ _ Ht) as [->|[r [-> Hf]]]; [left; reflexivity|].
    right; do 2 eexists; split; [reflexivity|exact Hf].
  - crunch; left; reflexivity.
Qed.

Lemma opt_body_fwd_other : forall a x, (forall c r, x <> 'tagged[c, Fk fun_nm r]) -> opt_body @ a @r x ==> x.
Proof.
  intros a x Hx; unfold opt_body.
  pose proof (get_tagged_spec x) as HG.
  destruct (tag_of x) as [[c n]|] eqn:E.
  - apply tag_of_some in E; subst x.
    pose proof (get_l_fk c n) as Hl; pose proof (get_r_fk c n) as Hr.
    assert (Hn : par_of fun_nm n = None).
    { destruct n as [| |h r]; try reflexivity; cbn [par_of].
      destruct (combination_eq_dec fun_nm h) as [<-|]; [exfalso; exact (Hx c r eq_refl)|reflexivity]. }
    assert (Ht : opt_tagp @ a @r c @r n @r 'tagged[c,n] ==> 'tagged[c,n]).
    { destruct (opt_fn_partial a) as [pf Hpf].
      unfold opt_tagp; pose proof (get_par_spec fun_nm n) as Hp; rewrite Hn in Hp; cbn [opt] in Hp; ev2. }
    destruct (appl_inv _ _ _ _ Ht) as [q1 [Hq1 H1]]; destruct (appl_inv _ _ _ _ Hq1) as [q2 [Hq2 H2]].
    destruct (app2_inv _ _ _ _ Hq2) as [q3 [Hq3 H3]].
    ev2.
  - destruct (opt_tagp_partial a) as [pt Hpt]; ev2.
Qed.

Lemma opt_body_fwd_fun : forall a c r w, opt_fn @ a @r r @r c @r Fk fun_nm r @r 'tagged[c, Fk fun_nm r] ==> w ->
  opt_body @ a @r 'tagged[c, Fk fun_nm r] ==> w.
Proof.
  intros a c r w H; unfold opt_body.
  pose proof (get_tagged_some c (Fk fun_nm r)) as HG.
  pose proof (get_l_fk c (Fk fun_nm r)) as Hl; pose proof (get_r_fk c (Fk fun_nm r)) as Hr.
  pose proof (opt_tagp_fwd_fun _ _ _ _ _ H) as Ht.
  destruct (appl_inv _ _ _ _ Ht) as [q1 [Hq1 H1]]; destruct (appl_inv _ _ _ _ Hq1) as [q2 [Hq2 H2]].
  destruct (app2_inv _ _ _ _ Hq2) as [q3 [Hq3 H3]].
  ev2.
Qed.

(** ** The declaration *)

Definition optim_nm : Combination := Nat.iter 50 Sm Lf.
Definition Optimisation : Combination := 'label[optim_nm].

Definition optim_carrier (a : Combination) : Combination := 'wait[opt_body, a].
Definition D_optim (a : Combination) : Combination := guard1 (optim_carrier a) '* upd_elim.

Definition optim_entry : Combination := Eval cbn -[equal optim_nm opt_body upd_elim] in to_tree
  (star "n" (star "a"
    (op equal @@ Ref "n" @@ Val optim_nm
       @@ (Val Lf @@ (''wait[Val equal, ''wait[Val opt_body, Ref "a"]] ''* Val upd_elim))
       @@ Val Lf))).

Local Opaque opt_body upd_elim.

Lemma optim_entry_inv : forall n a D, optim_entry @ n @r a ==> Sm D -> n = optim_nm /\ D = D_optim a.
Proof.
  intros n a D H; unfold optim_entry in H.
  pose proof (equal_bt n optim_nm) as He; inv_out He.
  destruct (combination_eq_dec n optim_nm) as [->|]; cbn [bt] in *; crunch; try (split; reflexivity).
Qed.

Lemma optim_entry_hit : forall a, optim_entry @ optim_nm @r a ==> Sm (D_optim a).
Proof. intros a; unfold optim_entry; pose proof (equal_eq optim_nm) as He; ev2. Qed.

Lemma optim_entry_miss : forall n a, n <> optim_nm -> optim_entry @ n @r a ==> Lf.
Proof. intros n a Hn; unfold optim_entry; pose proof (equal_neq _ _ Hn) as He; ev2. Qed.

Lemma optim_entry_partial : forall n, exists p, optim_entry @ n ==> p.
Proof.
  intros n; pose proof (equal_bt n optim_nm) as He; inv_out He.
  unfold optim_entry; eexists; ev2.
Qed.

Definition OO_fam : Combination := alt optim_entry F_fam.
Definition optim_ontology : Combination := rows_f FO_rows OO_fam.
Local Notation OO := optim_ontology.

Lemma OO_fam_partial : forall n, exists p, OO_fam @ n ==> p.
Proof. intros n; apply alt_partial, optim_entry_partial. Qed.

(** Names of the rows and families differ from [optim_nm]. *)
Ltac not_optim := let E := fresh in intro E; unfold optim_nm in E; cbn in E; discriminate E.

(** A family answer of [fun_ontology] at a name other than [optim_nm]. *)
Lemma OO_via_F : forall n v, n <> optim_nm -> lookup FO_rows n = None ->
  rows_f FO_rows F_fam @ n @r tp OO ==> v -> OO @ n @r tp OO ==> v.
Proof.
  intros n v Hn HL H; unfold OO; apply rows_f_miss; [exact HL|].
  apply alt_none; [apply optim_entry_miss, Hn|].
  destruct (rows_f_inv _ _ _ _ _ H) as [[D [HL' _]]|[_ HF]]; [rewrite HL in HL'; discriminate|exact HF].
Qed.

Lemma OO_optim : OO @ optim_nm @r tp OO ==> Sm (D_optim (tp OO)).
Proof.
  unfold OO; apply rows_f_miss; [reflexivity|].
  apply alt_some; [apply optim_entry_hit|apply F_fam_partial].
Qed.

Lemma OO_static : forall n D, lookup P_rows n = Some D -> OO @ n @r tp OO ==> Sm D.
Proof.
  intros n D H; destruct (OO_fam_partial n) as [p Hp]; unfold OO; eapply rows_f_hit; [eassumption|].
  unfold FO_rows, PO_rows; rewrite !lookup_app, H; reflexivity.
Qed.

Lemma OO_row : forall n D, lookup FO_rows n = Some D -> OO @ n @r tp OO ==> Sm D.
Proof.
  intros n D H; destruct (OO_fam_partial n) as [p Hp]; unfold OO; eapply rows_f_hit; eassumption.
Qed.

Lemma OO_fam_F : forall n a v, n <> optim_nm -> F_fam @ n @r a ==> v -> OO_fam @ n @r a ==> v.
Proof. intros n a v Hn H; unfold OO_fam; apply alt_none; [apply optim_entry_miss, Hn|exact H]. Qed.

Lemma OO_fam_miss : forall n v, lookup FO_rows n = None -> OO_fam @ n @r tp OO ==> v -> OO @ n @r tp OO ==> v.
Proof. intros n v HL H; unfold OO; apply rows_f_miss; assumption. Qed.

Lemma OO_update : OO @ update_nm @r tp OO ==> Sm (D_upd update_nm (tp OO)).
Proof.
  apply OO_fam_miss; [reflexivity|]. apply OO_fam_F; [not_optim|].
  apply alt_some; [apply alt_some; [apply P_fam_update|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Lemma OO_list : forall r, OO @ list_tag r @r tp OO ==> Sm (D_list r).
Proof.
  intros r; apply OO_fam_miss; [reflexivity|]. apply OO_fam_F; [not_optim|].
  apply alt_some; [apply alt_some; [apply P_fam_list|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Lemma OO_query : forall r, concreteb r = true -> OO @ query_tag r @r tp OO ==> Sm (D_query r (tp OO)).
Proof.
  intros r Hr; apply OO_fam_miss; [reflexivity|]. apply OO_fam_F; [not_optim|].
  apply alt_some; [apply alt_some; [apply P_fam_query; exact Hr|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Lemma OO_sum : forall r, OO @ Fk sum_nm r @r tp OO ==> Sm (D_sum r).
Proof.
  intros r; apply OO_fam_miss; [reflexivity|]. apply OO_fam_F; [not_optim|].
  apply alt_some; [apply alt_some; [apply P_fam_sum|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Lemma OO_opt : forall r, OO @ opt_tag r @r tp OO ==> Sm (D_opt r).
Proof.
  intros r; apply OO_fam_miss; [reflexivity|]. apply OO_fam_F; [not_optim|].
  apply alt_some; [apply alt_some; [apply P_fam_opt|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Local Transparent get_par.
Lemma OO_fun : forall r, OO @ Fk fun_nm r @r tp OO ==> Sm (fun_D r (tp OO)).
Proof.
  intros r; apply OO_fam_miss; [reflexivity|]. apply OO_fam_F; [not_optim|].
  apply alt_none; [apply PO_fam_miss_fun; left; reflexivity|].
  unfold fam_fun; apply alt_some; [apply fun_entry_hit|].
  apply alt_partial. pose proof (get_par_spec mkfun_nm (Fk fun_nm r)) as Hp; cbn [par_of] in Hp.
  destruct (combination_eq_dec mkfun_nm fun_nm) as [E|]; [discriminate|]; cbn [opt] in Hp.
  Local Transparent is_concrete. unfold mkfun_entry; eexists; ev2.
Qed.
Local Opaque get_par is_concrete.

Lemma OO_array : forall r, OO @ Fk array_nm r @r tp OO ==> Sm (D_array r).
Proof.
  intros r; apply OO_fam_miss; [reflexivity|]. apply OO_fam_F; [not_optim|].
  apply alt_some; [|apply fam_fun_partial]. unfold PO_fam.
  apply alt_none; [apply P_fam_miss_array|].
  unfold arr_fam; apply alt_some; [apply array_entry_hit|]. unfold no_rows; eexists; evaluate.
Qed.

(** ** Optimisation # U ==> Sm U *)

Lemma optim_elim_inv : forall a n r U V, elim_of @ D_optim a @r n @r r @r U ==> Sm V -> V = U.
Proof.
  intros a n r U V H; apply elim_of_inv in H. Local Transparent upd_elim. unfold upd_elim in H.
  invert_eval; reflexivity.
Qed.
Local Opaque upd_elim.

Theorem Optimisation_app : forall U, tp OO @ Optimisation @r U ==> Sm U.
Proof.
  intros U; eapply (tp_abs OO); [apply OO_optim|].
  apply elim_of_fwd. Local Transparent upd_elim. unfold upd_elim; evaluate.
Qed.
Local Opaque upd_elim.

Corollary Optimisation_app_Fun : forall A B, tp OO @ Optimisation @r Fun A B ==> Sm (Fun A B).
Proof. intros; apply Optimisation_app. Qed.

(** ** Soundness of the Optimisation declaration *)

Lemma optim_guard_inv : forall a C, guard_of @ D_optim a @r C ==> 'K -> C = optim_carrier a.
Proof.
  intros a C H; destruct (app2_inv _ _ _ _ H) as [g [Hg HC]].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC _ (guard1_spec _ C)) as E.
  destruct (combination_eq_dec (optim_carrier a) C); [auto|discriminate].
Qed.

(** What a member does: it returns its argument, or rewrites the carrier
    of a function-typed tag to a concrete carrier that the function guard
    admits. *)
Lemma optim_carrier_inv : forall a v w, optim_carrier a @ v ==> w ->
  w = v \/ exists c r c2, v = 'tagged[c, Fk fun_nm r] /\ mix3 @ c ==> c2 /\ concreteb c2 = true /\
    fun_guard r a @ c2 ==> 'K /\ w = 'tagged[c2, Fk fun_nm r].
Proof.
  intros a v w H; apply wait_eval_inv in H.
  destruct (opt_body_inv _ _ _ H) as [->|[c [r [-> Hf]]]]; [left; reflexivity|].
  destruct (opt_fn_inv _ _ _ _ _ _ Hf) as [c2 [g [Hm [Hg ->]]]].
  destruct (concreteb c2) eqn:Ec; [destruct (is_Kb g) eqn:Ek|]; cbn [andb]; [|left; reflexivity|left; reflexivity].
  right; exists c, r, c2; repeat split; try assumption.
  apply wait2_eval; rewrite (is_Kb_true _ Ek) in Hg; exact Hg.
Qed.

Theorem optim_decl_sound : decl_sound OO optim_nm (D_optim (tp OO)).
Proof.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  apply optim_elim_inv in HE; subst V.
  apply optim_guard_inv in HC; subst C.
  apply (concrete_type_forces OO) in Hc; [subst c|vm_compute; reflexivity].
  apply evaln_eval in Hw.
  destruct (optim_carrier_inv _ _ _ Hw) as [->|[c [r [c2 [-> [_ [Hc2 [Hg ->]]]]]]]]; [exact Hv|].
  apply infer_inv in Hv; inversion Hv; subst;
    [|match goal with E : tag_of _ = None |- _ => cbn in E; discriminate E end].
  eapply infer_tag; [assumption|apply concrete_is_self_typed, Hc2|apply OO_fun|].
  eapply app2; [apply guard_of_pair|exact Hg].
Qed.

(** ** Soundness of the ontology *)

Theorem optim_ontology_sound : ontology_sound OO.
Proof.
  intros n D H.
  destruct (rows_f_inv _ _ _ _ _ H) as [[D' [HL E]]|[_ HF]].
  - inversion E; subst. unfold FO_rows, PO_rows in HL; rewrite !lookup_app in HL.
    destruct (lookup P_rows n) as [D0|] eqn:HL0.
    + inversion HL; subst. apply (paper_parts_sound OO OO_static OO_update OO_list OO_query OO_sum); left; exact HL0.
    + cbn [lookup] in HL; destruct (combination_eq_dec gen_prepend_nm n) as [<-|Hn].
      * inversion HL; subst. apply gpre_decl_sound, OO_array.
      * destruct (combination_eq_dec gen_empty_nm n) as [<-|Hn2].
        -- inversion HL; subst. apply gemp_decl_sound, OO_array.
        -- destruct (combination_eq_dec gen_none_nm n) as [<-|Hn3].
           ++ inversion HL; subst. apply gen_none_decl_sound, OO_opt.
           ++ destruct (combination_eq_dec gen_lam_nm n) as [<-|Hn4]; [|discriminate HL].
              inversion HL; subst. apply glam_decl_sound, OO_fun.
  - unfold OO_fam in HF.
    destruct (alt_inv _ _ _ _ _ HF) as [[D' [H0 E]]|[[H0 HF']|[x [y [_ E]]]]]; [|..|discriminate].
    { inversion E; subst. destruct (optim_entry_inv _ _ _ H0) as [-> ->]. apply optim_decl_sound. }
    unfold F_fam in HF'.
    destruct (alt_inv _ _ _ _ _ HF') as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
    + inversion E; subst. unfold PO_fam in H1.
      destruct (alt_inv _ _ _ _ _ H1) as [[D2 [H3 E']]|[[H3 H4]|[x [y [_ E']]]]]; [|..|discriminate].
      * inversion E'; subst. apply (paper_parts_sound OO OO_static OO_update OO_list OO_query OO_sum); right; exact H3.
      * destruct (arr_fam_inv _ _ _ H4) as [r [-> ->]]. apply array_decl_sound.
    + destruct (fam_fun_inv _ _ _ H2) as [[r [-> ->]]|[r [-> [Hc ->]]]].
      * apply decl_sound_by_typing_values, fun_decl_sound_by_typing.
      * eapply ctor_decl_sound; [cbn; exact Hc|apply OO_fun|apply guard_of_pair].
Qed.

Corollary optim_ontology_typing_sound : typing_sound OO.
Proof. apply evaluation_preserves_typing, optim_ontology_sound. Qed.

Theorem optim_ontology_concrete : concrete OO.
Proof. apply concreteb_spec; vm_compute; reflexivity. Qed.
