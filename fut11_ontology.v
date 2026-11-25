(** * Futamura probe 11, part D2: the abstract type Optimise.

    Barry (2026-11-24): restrict to [Optimise # (U --> V) ==> Sm (U --> V)].
    [Optimise = label[optimise_nm]]; its eliminator [fun_elimO] gives
    [Sm U] when [U] is a function type [label[Fk fun_nm r]] and nothing
    otherwise.  The guard admits every carrier [wait2[opt_bodyO, a, o]]
    with [o] concrete, so each concrete rewrite [o] gives a member. *)

From Stdlib Require Import String List Bool Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates data_types lists
  department lists_rt queries self_typing sums glam array_family gen_none paper_ontology fun_ontology.
From BigStep Require Import fut_mix.
From BigStep Require Import fut11_carrier.
Open Scope string_scope.
Set Default Proof Using "Type".

Local Opaque equal decode_p get_l get_r get_s get_par is_concrete isK get_tagged fg_prog get_label.

(** ** Reading the rewrite off a carrier *)

Definition unstem : Combination := 'triage[Lf, 'I, Lf].
Definition get_o : Combination := Eval cbn -[get_l get_r] in to_tree
  (star "C" (op get_r @@ (op get_r @@ (Val unstem @@ (op get_l @@ Ref "C"))))).

Definition optimise_carrier (a o : Combination) : Combination := 'wait2[opt_bodyO, a, o].

(** [guard_prog @ a @ C] is [K] exactly when [C] is a carrier at [a]
    whose rewrite is concrete. *)
Definition guard_prog : Combination := Eval cbn -[equal is_concrete get_o opt_bodyO] in to_tree
  (star "a" (star "C"
    (op equal @@ Ref "C" @@ ''wait2[Val opt_bodyO, Ref "a", op get_o @@ Ref "C"]
       @@ (op is_concrete @@ (op get_o @@ Ref "C")) @@ Val 'KI))).

Definition unstem_of (t : Combination) : Combination := match t with Sm u => u | Lf => Lf | Fk x y => Fk x y end.
Definition o_of (C : Combination) : Combination := right_of (right_of (unstem_of (left_of C))).

Lemma unstem_spec : forall t, unstem @ t ==> unstem_of t.
Proof. intros [|u|x y]; unfold unstem; cbn; evaluate. Qed.

Lemma get_o_spec : forall C, get_o @ C ==> o_of C.
Proof.
  intros C; unfold get_o, o_of.
  pose proof (get_l_spec C) as H1. pose proof (unstem_spec (left_of C)) as H2.
  pose proof (get_r_spec (unstem_of (left_of C))) as H3.
  pose proof (get_r_spec (right_of (unstem_of (left_of C)))) as H4.
  Local Opaque unstem. ev2.
Qed.

Lemma o_of_carrier : forall a o, o_of (optimise_carrier a o) = o.
Proof. reflexivity. Qed.

Local Opaque get_o opt_bodyO.

Lemma guard_prog_val : forall a C, guard_prog @ a @r C ==>
  (if combination_eq_dec C (optimise_carrier a (o_of C)) then (if concreteb (o_of C) then 'K else 'KI) else 'KI).
Proof.
  intros a C; unfold guard_prog, optimise_carrier.
  pose proof (get_o_spec C) as Hg.
  pose proof (equal_bt' C ('wait2[opt_bodyO, a, o_of C])) as He.
  pose proof (is_concrete_spec (o_of C)) as Hc.
  destruct (combination_eq_dec C _); destruct (concreteb (o_of C)); ev2.
Qed.

Lemma guard_prog_hit : forall a o, concreteb o = true -> guard_prog @ a @r optimise_carrier a o ==> 'K.
Proof.
  intros a o Ho. pose proof (guard_prog_val a (optimise_carrier a o)) as H.
  rewrite o_of_carrier, Ho in H. destruct (combination_eq_dec _ _) as [_|n]; [exact H|congruence].
Qed.

Lemma guard_prog_inv : forall a C, guard_prog @ a @r C ==> 'K ->
  exists o, C = optimise_carrier a o /\ concreteb o = true.
Proof.
  intros a C H. pose proof (eval_deterministic _ _ H _ (guard_prog_val a C)) as E.
  exists (o_of C); destruct (combination_eq_dec _ _) as [EC|]; [|discriminate].
  destruct (concreteb (o_of C)) eqn:Ec; [split; [exact EC|reflexivity]|discriminate].
Qed.

(** ** The eliminator: function types only *)

Definition fun_elimO : Combination := Eval cbn -[get_label get_par fun_nm] in to_tree
  (star "n" (star "a" (star "U"
    (''triage[Val Lf,
              star "m" (''triage[Val Lf, star "r" (Val Lf @@ Ref "U"), Val ('K1 ('K1 Lf))]
                          @@ (op (get_par fun_nm) @@ Ref "m")),
              Val ('K1 ('K1 Lf))] @@ (op get_label @@ Ref "U"))))).

Definition is_fun_type (U : Combination) : Prop := exists r, U = 'label[Fk fun_nm r].

Lemma fun_elimO_hit : forall n a r, fun_elimO @ n @r a @r 'label[Fk fun_nm r] ==> Sm ('label[Fk fun_nm r]).
Proof.
  intros n a r; unfold fun_elimO.
  pose proof (get_label_spec ('label[Fk fun_nm r])) as HL; rewrite label_of_label in HL; cbn [opt] in HL.
  pose proof (get_par_spec fun_nm (Fk fun_nm r)) as Hp; cbn [par_of] in Hp.
  destruct (combination_eq_dec fun_nm fun_nm) as [_|]; [|congruence]; cbn [opt] in Hp.
  ev2.
Qed.

Lemma fun_elimO_inv : forall n a U V, fun_elimO @ n @r a @r U ==> Sm V -> V = U /\ is_fun_type U.
Proof.
  intros n a U V H; unfold fun_elimO in H.
  pose proof (get_label_spec U) as HL.
  destruct (label_of U) as [m|] eqn:El; cbn [opt] in HL; [|crunch].
  pose proof (get_par_spec fun_nm m) as Hp.
  destruct (par_of fun_nm m) as [r|] eqn:Ep; cbn [opt] in Hp; crunch.
  apply label_of_some in El; apply par_of_some in Ep; subst. split; [reflexivity|eexists; reflexivity].
Qed.

(** ** The declaration *)

Definition optimise_nm : Combination := Nat.iter 50 Sm Lf.
Definition Optimise : Combination := 'label[optimise_nm].

Definition D_optimise (a : Combination) : Combination := 'wait[guard_prog, a] '* fun_elimO.

Definition optimise_entry : Combination := Eval cbn -[equal optimise_nm guard_prog fun_elimO] in to_tree
  (star "n" (star "a"
    (op equal @@ Ref "n" @@ Val optimise_nm
       @@ (Val Lf @@ (''wait[Val guard_prog, Ref "a"] ''* Val fun_elimO))
       @@ Val Lf))).

Local Opaque guard_prog fun_elimO.

Lemma optimise_entry_inv : forall n a D, optimise_entry @ n @r a ==> Sm D -> n = optimise_nm /\ D = D_optimise a.
Proof.
  intros n a D H; unfold optimise_entry in H.
  pose proof (equal_bt n optimise_nm) as He; inv_out He.
  destruct (combination_eq_dec n optimise_nm) as [->|]; cbn [bt] in *; crunch; try (split; reflexivity).
Qed.

Lemma optimise_entry_hit : forall a, optimise_entry @ optimise_nm @r a ==> Sm (D_optimise a).
Proof. intros a; unfold optimise_entry; pose proof (equal_eq optimise_nm) as He; ev2. Qed.

Lemma optimise_entry_miss : forall n a, n <> optimise_nm -> optimise_entry @ n @r a ==> Lf.
Proof. intros n a Hn; unfold optimise_entry; pose proof (equal_neq _ _ Hn) as He; ev2. Qed.

Lemma optimise_entry_partial : forall n, exists p, optimise_entry @ n ==> p.
Proof.
  intros n; pose proof (equal_bt n optimise_nm) as He; inv_out He.
  unfold optimise_entry; eexists; ev2.
Qed.

Definition OP_fam : Combination := alt optimise_entry F_fam.
Definition optimise_ontology : Combination := rows_f FO_rows OP_fam.
Local Notation OP := optimise_ontology.

Lemma OP_fam_partial : forall n, exists p, OP_fam @ n ==> p.
Proof. intros n; apply alt_partial, optimise_entry_partial. Qed.

Ltac not_optim := let E := fresh in intro E; unfold optimise_nm in E; cbn in E; discriminate E.

Lemma OP_optim : OP @ optimise_nm @r tp OP ==> Sm (D_optimise (tp OP)).
Proof.
  unfold OP; apply rows_f_miss; [reflexivity|].
  apply alt_some; [apply optimise_entry_hit|apply F_fam_partial].
Qed.

Lemma OP_static : forall n D, lookup P_rows n = Some D -> OP @ n @r tp OP ==> Sm D.
Proof.
  intros n D H; destruct (OP_fam_partial n) as [p Hp]; unfold OP; eapply rows_f_hit; [eassumption|].
  unfold FO_rows, PO_rows; rewrite !lookup_app, H; reflexivity.
Qed.

Lemma OP_fam_F : forall n a v, n <> optimise_nm -> F_fam @ n @r a ==> v -> OP_fam @ n @r a ==> v.
Proof. intros n a v Hn H; unfold OP_fam; apply alt_none; [apply optimise_entry_miss, Hn|exact H]. Qed.

Lemma OP_fam_miss : forall n v, lookup FO_rows n = None -> OP_fam @ n @r tp OP ==> v -> OP @ n @r tp OP ==> v.
Proof. intros n v HL H; unfold OP; apply rows_f_miss; assumption. Qed.

Lemma OP_update : OP @ update_nm @r tp OP ==> Sm (D_upd update_nm (tp OP)).
Proof.
  apply OP_fam_miss; [reflexivity|]. apply OP_fam_F; [not_optim|].
  apply alt_some; [apply alt_some; [apply P_fam_update|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Lemma OP_list : forall r, OP @ list_tag r @r tp OP ==> Sm (D_list r).
Proof.
  intros r; apply OP_fam_miss; [reflexivity|]. apply OP_fam_F; [not_optim|].
  apply alt_some; [apply alt_some; [apply P_fam_list|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Lemma OP_query : forall r, concreteb r = true -> OP @ query_tag r @r tp OP ==> Sm (D_query r (tp OP)).
Proof.
  intros r Hr; apply OP_fam_miss; [reflexivity|]. apply OP_fam_F; [not_optim|].
  apply alt_some; [apply alt_some; [apply P_fam_query; exact Hr|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Lemma OP_sum : forall r, OP @ Fk sum_nm r @r tp OP ==> Sm (D_sum r).
Proof.
  intros r; apply OP_fam_miss; [reflexivity|]. apply OP_fam_F; [not_optim|].
  apply alt_some; [apply alt_some; [apply P_fam_sum|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Lemma OP_opt : forall r, OP @ opt_tag r @r tp OP ==> Sm (D_opt r).
Proof.
  intros r; apply OP_fam_miss; [reflexivity|]. apply OP_fam_F; [not_optim|].
  apply alt_some; [apply alt_some; [apply P_fam_opt|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Local Transparent get_par.
Lemma OP_fun : forall r, OP @ Fk fun_nm r @r tp OP ==> Sm (fun_D r (tp OP)).
Proof.
  intros r; apply OP_fam_miss; [reflexivity|]. apply OP_fam_F; [not_optim|].
  apply alt_none; [apply PO_fam_miss_fun; left; reflexivity|].
  unfold fam_fun; apply alt_some; [apply fun_entry_hit|].
  apply alt_partial. pose proof (get_par_spec mkfun_nm (Fk fun_nm r)) as Hp; cbn [par_of] in Hp.
  destruct (combination_eq_dec mkfun_nm fun_nm) as [E|]; [discriminate|]; cbn [opt] in Hp.
  Local Transparent is_concrete. unfold mkfun_entry; eexists; ev2.
Qed.
Local Opaque get_par is_concrete.

Lemma OP_array : forall r, OP @ Fk array_nm r @r tp OP ==> Sm (D_array r).
Proof.
  intros r; apply OP_fam_miss; [reflexivity|]. apply OP_fam_F; [not_optim|].
  apply alt_some; [|apply fam_fun_partial]. unfold PO_fam.
  apply alt_none; [apply P_fam_miss_array|].
  unfold arr_fam; apply alt_some; [apply array_entry_hit|]. unfold no_rows; eexists; evaluate.
Qed.

(** ** Optimise # (A --> B) ==> Sm (A --> B), and nothing else *)

Theorem Optimise_app_Fun : forall A B, tp OP @ Optimise @r Fun A B ==> Sm (Fun A B).
Proof.
  intros A B; eapply (tp_abs OP); [apply OP_optim|].
  apply elim_of_fwd. unfold Fun, fun_tag. apply fun_elimO_hit.
Qed.

Theorem Optimise_app_inv : forall U V, tp OP @ Optimise @r U ==> Sm V -> V = U /\ is_fun_type U.
Proof.
  intros U V H; apply tp_inv in H; inversion H; subst;
    try (match goal with H' : label_of _ = None |- _ => cbn in H'; discriminate end).
  match goal with H1 : OP @ _ @r _ ==> Sm ?D |- _ =>
    pose proof (eval_deterministic _ _ H1 _ OP_optim) as E; inversion E; subst end.
  match goal with H2 : elim_of @ _ @r _ @r _ @r _ ==> _ |- _ =>
    apply elim_of_inv, fun_elimO_inv in H2; exact H2 end.
Qed.

(** ** Soundness of the declaration *)

Lemma wait2_concreteb : forall M a o, concreteb ('wait2[M, a, o]) = concreteb M && concreteb a && concreteb o.
Proof.
  intros M a o; cbn [concreteb label_pair negb andb].
  destruct (concreteb M), (concreteb a), (concreteb o); reflexivity.
Qed.

Lemma opt_bodyO_concrete : concreteb opt_bodyO = true.
Proof. Local Transparent opt_bodyO. vm_compute; reflexivity. Qed.
Local Opaque opt_bodyO.

Lemma tpOP_concrete : concreteb (tp OP) = true.
Proof. vm_compute; reflexivity. Qed.

Lemma optimise_carrier_concrete : forall o, concreteb o = true -> concreteb (optimise_carrier (tp OP) o) = true.
Proof.
  intros o Ho; unfold optimise_carrier; rewrite wait2_concreteb, opt_bodyO_concrete, tpOP_concrete, Ho; reflexivity.
Qed.

Lemma optimise_guard_inv : forall a C, guard_of @ D_optimise a @r C ==> 'K ->
  exists o, C = optimise_carrier a o /\ concreteb o = true.
Proof.
  intros a C H; destruct (app2_inv _ _ _ _ H) as [g [Hg HC]].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  apply wait_eval_inv in HC. exact (guard_prog_inv a C HC).
Qed.

Lemma optimise_carrier_inv : forall a o v w, optimise_carrier a o @ v ==> w ->
  w = v \/ (tag_of v = None /\ o @ v ==> w) \/ exists c r c2, v = 'tagged[c, Fk fun_nm r] /\ o @ c ==> c2 /\ concreteb c2 = true /\
    fun_guard r a @ c2 ==> 'K /\ w = 'tagged[c2, Fk fun_nm r].
Proof.
  intros a o v w H; apply wait2_eval_inv in H.
  destruct (opt_bodyO_inv _ _ _ _ H) as [->|[Hu|[c [r [-> Hf]]]]]; [left; reflexivity|right; left; exact Hu|].
  destruct (opt_fnO_inv _ _ _ _ _ _ _ Hf) as [c2 [g [Hm [Hg ->]]]].
  destruct (concreteb c2) eqn:Ec; [destruct (is_Kb g) eqn:Ek|]; cbn [andb]; [|left; reflexivity|left; reflexivity].
  right; right; exists c, r, c2; repeat split; try assumption.
  apply wait2_eval; rewrite (is_Kb_true _ Ek) in Hg; exact Hg.
Qed.

Theorem optimise_decl_sound : decl_sound OP optimise_nm (D_optimise (tp OP)).
Proof.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  apply elim_of_inv, fun_elimO_inv in HE; destruct HE as [-> [r0 ->]].
  apply optimise_guard_inv in HC; destruct HC as [o [-> Ho]].
  apply (concrete_type_forces OP) in Hc; [subst c|apply optimise_carrier_concrete, Ho].
  apply evaln_eval in Hw.
  destruct (optimise_carrier_inv _ _ _ _ Hw) as [->|[[Hu _]|[c [r [c2 [-> [_ [Hc2 [Hg ->]]]]]]]]]; [exact Hv| |].
  { destruct (no_junk OP v _ Hv) as [f [F [D [-> _]]]]. cbn in Hu; discriminate Hu. }
  apply infer_inv in Hv; inversion Hv; subst;
    [|match goal with E : tag_of _ = None |- _ => cbn in E; discriminate E end].
  eapply infer_tag; [assumption|apply concrete_is_self_typed, Hc2|apply OP_fun|].
  eapply app2; [apply guard_of_pair|exact Hg].
Qed.

(** ** Soundness of the ontology *)

Theorem optimise_ontology_sound : ontology_sound OP.
Proof.
  intros n D H.
  destruct (rows_f_inv _ _ _ _ _ H) as [[D' [HL E]]|[_ HF]].
  - inversion E; subst. unfold FO_rows, PO_rows in HL; rewrite !lookup_app in HL.
    destruct (lookup P_rows n) as [D0|] eqn:HL0.
    + inversion HL; subst. apply (paper_parts_sound OP OP_static OP_update OP_list OP_query OP_sum); left; exact HL0.
    + cbn [lookup] in HL; destruct (combination_eq_dec gen_prepend_nm n) as [<-|Hn].
      * inversion HL; subst. apply gpre_decl_sound, OP_array.
      * destruct (combination_eq_dec gen_empty_nm n) as [<-|Hn2].
        -- inversion HL; subst. apply gemp_decl_sound, OP_array.
        -- destruct (combination_eq_dec gen_none_nm n) as [<-|Hn3].
           ++ inversion HL; subst. apply gen_none_decl_sound, OP_opt.
           ++ destruct (combination_eq_dec gen_lam_nm n) as [<-|Hn4]; [|discriminate HL].
              inversion HL; subst. apply glam_decl_sound, OP_fun.
  - unfold OP_fam in HF.
    destruct (alt_inv _ _ _ _ _ HF) as [[D' [H0 E]]|[[H0 HF']|[x [y [_ E]]]]]; [|..|discriminate].
    { inversion E; subst. destruct (optimise_entry_inv _ _ _ H0) as [-> ->]. apply optimise_decl_sound. }
    unfold F_fam in HF'.
    destruct (alt_inv _ _ _ _ _ HF') as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
    + inversion E; subst. unfold PO_fam in H1.
      destruct (alt_inv _ _ _ _ _ H1) as [[D2 [H3 E']]|[[H3 H4]|[x [y [_ E']]]]]; [|..|discriminate].
      * inversion E'; subst. apply (paper_parts_sound OP OP_static OP_update OP_list OP_query OP_sum); right; exact H3.
      * destruct (arr_fam_inv _ _ _ H4) as [r [-> ->]]. apply array_decl_sound.
    + destruct (fam_fun_inv _ _ _ H2) as [[r [-> ->]]|[r [-> [Hc ->]]]].
      * apply decl_sound_by_typing_values, fun_decl_sound_by_typing.
      * eapply ctor_decl_sound; [cbn; exact Hc|apply OP_fun|apply guard_of_pair].
Qed.

Theorem optimise_ontology_concrete : concrete OP.
Proof. apply concreteb_spec; vm_compute; reflexivity. Qed.
