(** * r119 (2026-12-05): named singletons (DESIGN_FLAT stage 1, on src_type42).
      Sg[X] = label[Fk sg_nm X],   sg[X] = tagged[K, Fk sg_nm X],   sg_nm = Sm^118 Lf.
    The guard admits exactly the carrier type K; the eliminator refuses.  Since
    src_type42 accepts any tree as a name, X is held raw, with no quotation:
    the type Sg[X] holds it for the type level, the value sg[X] for run time
    (sg_read).  A tree whose only tags are singletons (sg_ok) has the type sty,
    the tree with each singleton replaced by its type (sg_typed), and is the
    only value of that type (sg_unique). *)
From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing soundness rows.
From Reflect Require Import r47.
Open Scope string_scope.

(** ** The family *)
Definition sg_nm : Combination := Nat.iter 118 Sm Lf.
Definition Sg (X : Combination) : Combination := 'label[Fk sg_nm X].
Definition sg (X : Combination) : Combination := 'tagged['K, Fk sg_nm X].
Definition D_Sg : Combination := guard1 'K '* thm_elim.

Definition sg_entry : Combination := Eval cbv -[get_par sg_nm guard1 thm_elim] in to_tree
  (star "n" (star "a"
    (''onStem1 (star "r" (Val Lf @@ Val D_Sg))
       @@ (Val (get_par sg_nm) @@ Ref "n")))).

Definition declares_Sg (O : Combination) : Prop :=
  forall x D, O @ Fk sg_nm x @r tp O ==> Sm D <-> D = D_Sg.

Local Opaque get_par get_label get_tagged equal guard1.
Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].

Lemma sg_entry_hit : forall x a, sg_entry @ Fk sg_nm x @r a ==> Sm D_Sg.
Proof.
  intros x a; unfold sg_entry.
  pose proof (get_par_spec sg_nm (Fk sg_nm x)) as Hp; cbn [par_of] in Hp.
  destruct (combination_eq_dec sg_nm sg_nm) as [_|C]; [|contradiction]; cbn [opt] in Hp.
  run.
Qed.
Lemma sg_entry_inv : forall n a D, sg_entry @ n @r a ==> Sm D -> exists x, n = Fk sg_nm x /\ D = D_Sg.
Proof.
  intros n a D H; unfold sg_entry in H.
  pose proof (get_par_spec sg_nm n) as Hp.
  destruct (par_of sg_nm n) as [r|] eqn:Ep; cbn [opt] in Hp; crunch.
  eexists; split; [apply par_of_some; eassumption|reflexivity].
Qed.
Lemma sg_entry_miss : forall n a, par_of sg_nm n = None -> sg_entry @ n @r a ==> Lf.
Proof.
  intros n a H; unfold sg_entry.
  pose proof (get_par_spec sg_nm n) as Hp; rewrite H in Hp; cbn [opt] in Hp.
  run.
Qed.

(** ** Guard and eliminator *)
Lemma sg_guard_hit : guard_of @ D_Sg @r 'K ==> 'K.
Proof.
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec 'K 'K) as G. destruct (combination_eq_dec 'K 'K); [exact G|contradiction].
Qed.
Lemma sg_guard_inv : forall F, guard_of @ D_Sg @r F ==> 'K -> F = 'K.
Proof.
  intros F H. apply BigStep.typing.app2_inv in H as [g [G1 G2]].
  pose proof (eval_deterministic _ _ G1 _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ G2 _ (guard1_spec 'K F)) as E.
  destruct (combination_eq_dec 'K F) as [<-|]; [reflexivity|discriminate].
Qed.
(** The eliminator thm_elim refuses every argument, whatever the guard. *)
Lemma thm_elim_refuses : forall g n r U V, ~ elim_of @ (g '* thm_elim) @r n @r r @r U ==> Sm V.
Proof.
  intros g n r U V HE.
  destruct (appl_inv _ _ _ _ HE) as [p [Hp Hq]].
  destruct (appl_inv _ _ _ _ Hp) as [p2 [Hp2 Hq2]].
  destruct (BigStep.typing.app2_inv _ _ _ _ Hp2) as [p3 [Hp3 Hq3]].
  pose proof (eval_deterministic _ _ Hp3 _ (elim_of_pair _ _)) as ->.
  assert (E1 : thm_elim @ n ==> 'K1 ('K1 Lf)) by (unfold thm_elim; evaluate).
  pose proof (eval_deterministic _ _ Hq3 _ E1) as ->.
  assert (E2 : ('K1 ('K1 Lf)) @ r ==> 'K1 Lf) by evaluate.
  pose proof (eval_deterministic _ _ Hq2 _ E2) as ->.
  assert (E3 : ('K1 Lf) @ U ==> Lf) by evaluate.
  pose proof (eval_deterministic _ _ Hq _ E3). discriminate.
Qed.
Lemma sg_elim_refuses : forall n r U V, ~ elim_of @ D_Sg @r n @r r @r U ==> Sm V.
Proof. intros; apply thm_elim_refuses. Qed.
Theorem sg_decl_sound : forall O x, decl_sound O (Fk sg_nm x) D_Sg.
Proof.
  intros O x. apply decl_sound_by_typing_values. intros C U V _ HE.
  exfalso; exact (sg_elim_refuses _ _ _ _ HE).
Qed.

(** ** Run time: a program reads the datum from the value *)
Definition sg_read : Combination := Eval cbv -[get_tagged get_par sg_nm] in to_tree
  (star "v" (''onStem1 (star "p" (''triage[Val Lf, Val Lf,
       star "f" (star "n" (''onStem1 (star "x" (Ref "x")) @@ (Val (get_par sg_nm) @@ Ref "n")))] @@ Ref "p"))
     @@ (Val get_tagged @@ Ref "v"))).
Theorem sg_read_ok : forall X, sg_read @ sg X ==> X.
Proof.
  intros X. unfold sg.
  pose proof (get_tagged_spec ('tagged['K, Fk sg_nm X])) as H1; cbn [tag_of] in H1.
  pose proof (get_par_spec sg_nm (Fk sg_nm X)) as H2; cbn [par_of] in H2.
  destruct (combination_eq_dec sg_nm sg_nm) as [_|C]; [|contradiction]; cbn [opt] in H2.
  unfold sg_read; run.
Qed.

(** ** Trees whose only tags are singletons *)
Definition is_sg (t : Combination) : option Combination :=
  match tag_of t with
  | Some (Sm Lf, Fk h x) => if combination_eq_dec h sg_nm then Some x else None
  | _ => None end.

Fixpoint sty (t : Combination) : Combination :=
  match is_sg t with Some x => Sg x | None =>
  match t with Lf => Lf | Sm u => Sm (sty u) | Fk u v => Fk (sty u) (sty v) end end.
Fixpoint sg_ok (t : Combination) : bool :=
  match is_sg t with Some _ => true | None =>
  match t with Lf => true | Sm u => sg_ok u
  | Fk u v => match tag_of t with Some _ => false | None =>
      negb (label_pair (sty u) (sty v)) && sg_ok u && sg_ok v end end end.

Lemma is_sg_some : forall t x, is_sg t = Some x -> t = sg x.
Proof.
  intros t x H. unfold is_sg in H. destruct (tag_of t) as [[f n]|] eqn:E; [|discriminate].
  apply tag_of_some in E; subst.
  destruct f as [|[| |]|]; try discriminate. destruct n as [| |h y]; try discriminate.
  destruct (combination_eq_dec h sg_nm); [subst; inversion H; subst; reflexivity|discriminate].
Qed.
Lemma is_sg_sg : forall x, is_sg (sg x) = Some x.
Proof. intros x. unfold is_sg, sg. cbn [tag_of]. destruct (combination_eq_dec sg_nm sg_nm); [reflexivity|contradiction]. Qed.
Lemma sty_sg : forall x, sty (sg x) = Sg x.
Proof. intros x. reflexivity. Qed.
Lemma sg_ok_concrete : forall c, concreteb c = true -> sg_ok c = true /\ sty c = c.
Proof.
  induction c as [|u IH|u IHu v IHv]; intros H.
  - split; reflexivity.
  - cbn in H |- *. destruct (IH H) as [A B]. rewrite A, B. split; reflexivity.
  - assert (Es : is_sg (Fk u v) = None).
    { unfold is_sg. rewrite (concrete_no_tag u v H). reflexivity. }
    destruct (concrete_Fk _ _ H) as [HL [H1 H2]].
    destruct (IHu H1) as [A1 B1]. destruct (IHv H2) as [A2 B2].
    cbn [sg_ok sty]. rewrite Es, (concrete_no_tag u v H), A1, A2, B1, B2, HL. split; reflexivity.
Qed.

(** ** At any ontology that declares the singletons *)
Section Singletons.
Variable O : Combination.
Hypothesis HS : declares_Sg O.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

Theorem sg_typed_one : forall X, sg X : Sg X.
Proof.
  intros X. apply (infer_tag O 'K (Fk sg_nm X) 'K D_Sg).
  - apply concrete_is_self_typed; reflexivity.
  - apply (proj2 (HS X D_Sg)); reflexivity.
  - exact sg_guard_hit.
Qed.

Theorem sg_value : forall v X, v : Sg X -> v = sg X.
Proof.
  intros v X H. destruct (no_junk O v _ H) as [f [F [D [-> [Hf [HD HG]]]]]].
  apply (proj1 (HS X D)) in HD. subst D.
  apply sg_guard_inv in HG. subst F.
  rewrite (concrete_type_forces O 'K f eq_refl Hf). reflexivity.
Qed.

Theorem sg_typed : forall t, sg_ok t = true -> t : sty t.
Proof.
  induction t as [|u IH|u IHu v IHv]; intros H.
  - apply infer_leaf.
  - cbn [sg_ok sty is_sg tag_of] in *. apply infer_stem, IH, H.
  - destruct (is_sg (Fk u v)) as [x|] eqn:Es.
    + apply is_sg_some in Es as E. cbn [sty]. rewrite Es. rewrite E. apply sg_typed_one.
    + cbn [sg_ok] in H. rewrite Es in H. cbn [sty]. rewrite Es.
      destruct (tag_of (Fk u v)) eqn:Et; [discriminate|].
      apply andb_prop in H as [H Hv]. apply andb_prop in H as [Hl Hu].
      apply infer_fork; auto. now apply negb_true_iff in Hl.
Qed.

Theorem sg_unique : forall t v, sg_ok t = true -> v : sty t -> v = t.
Proof.
  induction t as [|u IH|u IHu w IHw]; intros v Hok H.
  - apply (type_Lf_inv O); exact H.
  - cbn [sty sg_ok is_sg tag_of] in *. destruct (type_Sm_inv O _ _ H) as [u' [-> Hu]]. f_equal; auto.
  - destruct (is_sg (Fk u w)) as [x|] eqn:Es.
    + cbn [sty] in H. rewrite Es in H. rewrite (is_sg_some _ _ Es). exact (sg_value _ _ H).
    + cbn [sg_ok] in Hok. rewrite Es in Hok. cbn [sty] in H. rewrite Es in H.
      destruct (tag_of (Fk u w)) eqn:Et; [discriminate|].
      apply andb_prop in Hok as [Hok Hw]. apply andb_prop in Hok as [Hl Hu].
      destruct (type_Fk_inv O _ _ _ H) as [[n E]|[u1 [u2 [-> [_ [H1 [H2 _]]]]]]].
      * apply negb_true_iff in Hl. injection E as E1 E2. rewrite E1, E2 in Hl. discriminate.
      * f_equal; [apply IHu|apply IHw]; assumption.
Qed.

Corollary sg_singleton : forall t v, sg_ok t = true -> (v : sty t <-> v = t).
Proof. intros t v H; split; [apply sg_unique, H|intros ->; apply sg_typed, H]. Qed.
End Singletons.

(** ** The ontology of singletons alone *)
Definition O_Sg : Combination := sg_entry.
Theorem O_Sg_declares : declares_Sg O_Sg.
Proof.
  intros x D; split; [intros H; destruct (sg_entry_inv _ _ _ H) as [y [E ->]]; reflexivity|intros ->; apply sg_entry_hit].
Qed.
Theorem O_Sg_sound : ontology_sound O_Sg.
Proof. intros n D H. destruct (sg_entry_inv _ _ _ H) as [x [-> ->]]. apply sg_decl_sound. Qed.

(** An example: a non-concrete datum, held raw. *)
Definition X_ex : Combination := Fk ('label[Lf]) ('label['K]).
Example X_ex_not_concrete : concreteb X_ex = false. Proof. reflexivity. Qed.
Example sg_X_ex_typed : infer O_Sg @ sg X_ex ==> Sm (Sg X_ex).
Proof. apply sg_typed_one, O_Sg_declares. Qed.
Example carrier_ex : let t := 'S2['K1 'K, Fk ('K1 (sg X_ex)) ('K1 (sg (Fk X_ex X_ex)))] in
  sg_ok t = true /\ infer O_Sg @ t ==> Sm (sty t).
Proof. split; [vm_compute; reflexivity|apply sg_typed; [apply O_Sg_declares|vm_compute; reflexivity]]. Qed.

Definition r119_results := (sg_entry_hit, sg_entry_inv, sg_guard_hit, sg_guard_inv, thm_elim_refuses, sg_elim_refuses, sg_decl_sound,
  sg_read_ok, sg_ok_concrete, sg_typed_one, sg_value, sg_typed, sg_unique, sg_singleton,
  O_Sg_declares, O_Sg_sound, sg_X_ex_typed, carrier_ex).
Print Assumptions r119_results.
