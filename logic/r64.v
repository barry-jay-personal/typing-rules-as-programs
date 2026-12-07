(** * r64 (2026-12-03): a proof type for each statement.
    Thm (r63) forgets the statement: its values are the checked certificates,
    whatever they prove.  Here the statement is kept in the type.  As the
    companion's arrays keep code and length in their names, the family
    Proof[S] = label[Fk prf_nm (qT S)] has the quoted statement in its name, and
    its guard admits the carrier K1 X when the checker program, on the
    unquoted X, returns exactly the unquoted statement of the name.
    So a value of type Proof[S] is a proof of S, and S holds. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r48 r49 r51 r53 r54 r57 r59 r60 r61 r62 r63.
Open Scope string_scope.

Definition prf_nm : Combination := Nat.iter 51 Sm Lf.
Definition prf_name (S : Combination) : Combination := Fk prf_nm (qT S).
Definition Proof (S : Combination) : Combination := 'label[prf_name S].

(** The guard at the name Fk prf_nm r: K1 X is admitted when the checker's
    answer on the unquoted X is a fork equal to the unquoted r. *)
Definition pg_prog : Combination := Eval cbv -[chkLP dqP equal] in to_tree (star "r" (star "F"
  (case3 (Ref "F") (Val 'KI) "u" (Val 'KI) "a" "X"
     (case3 (Ref "a")
        (case3 (Val chkLP @@ fk (Val Lf) (Val dqP @@ Ref "X")) (Val 'KI) "u" (Val 'KI) "x" "y"
           (Val equal @@ fk (Ref "x") (Ref "y") @@ (Val dqP @@ Ref "r")))
        "u" (Val 'KI) "x" "y" (Val 'KI))))).
Definition prf_guard (r : Combination) : Combination := 'wait[pg_prog, r].
Definition D_prf (r : Combination) : Combination := prf_guard r '* thm_elim.

(** The family entry: at a name Fk prf_nm r, the declaration D_prf r. *)
Definition prf_entry : Combination := Eval cbv -[get_par prf_nm pg_prog thm_elim] in to_tree
  (star "n" (star "a"
    (''onStem1 (star "r" (Val Lf @@ (''wait[Val pg_prog, Ref "r"] ''* Val thm_elim)))
       @@ (Val (get_par prf_nm) @@ Ref "n")))).
Definition O_prf : Combination := alt prf_entry no_rows.

Local Opaque equal chkLP dqP get_par.

Definition pgF (r F : Combination) : Combination :=
  match F with
  | Fk Lf X => match optS (chkL (dqT X)) with
               | Fk x y => bt (if combination_eq_dec (Fk x y) (dqT r) then true else false)
               | _ => 'KI end
  | _ => 'KI end.

Lemma prf_guard_ok : forall r F, prf_guard r @ F ==> pgF r F.
Proof.
  intros r F. unfold prf_guard. apply wait_eval.
  destruct F as [|u|a X]; [unfold pg_prog; evaluate2; repeat first [eassumption | progress evaluate2]|unfold pg_prog; evaluate2; repeat first [eassumption | progress evaluate2]|].
  destruct a as [|u|a1 a2]; cbn [pgF]; [|unfold pg_prog; evaluate2; repeat first [eassumption | progress evaluate2]..].
  pose proof (chkLP_ok (dqT X)) as K. pose proof (dqP_ok X) as K2. pose proof (dqP_ok r) as K3.
  destruct (optS (chkL (dqT X))) as [|s|s1 s2] eqn:E;
    [| |pose proof (equal_bt (Fk s1 s2) (dqT r)) as K4; destruct (appl_inv _ _ _ _ K4) as [w [K5 K6]]];
    unfold pg_prog; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

(** ** The family is sound: every eliminator refuses everything. *)
Lemma prf_decl_sound : forall O r, decl_sound O (Fk prf_nm r) (D_prf r).
Proof.
  intros O r. apply decl_sound_by_typing_values. intros C U V _ HE.
  destruct (appl_inv _ _ _ _ HE) as [p [Hp Hq]].
  destruct (appl_inv _ _ _ _ Hp) as [p2 [Hp2 Hq2]].
  destruct (BigStep.typing.app2_inv _ _ _ _ Hp2) as [p3 [Hp3 Hq3]].
  pose proof (eval_deterministic _ _ Hp3 _ (elim_of_pair _ _)) as ->.
  assert (E1 : thm_elim @ Fk prf_nm r ==> 'K1 ('K1 Lf)) by (unfold thm_elim; evaluate).
  pose proof (eval_deterministic _ _ Hq3 _ E1) as ->.
  assert (E2 : ('K1 ('K1 Lf)) @ tp O ==> 'K1 Lf) by evaluate.
  pose proof (eval_deterministic _ _ Hq2 _ E2) as ->.
  assert (E3 : ('K1 Lf) @ U ==> Lf) by evaluate.
  pose proof (eval_deterministic _ _ Hq _ E3). discriminate.
Qed.

Lemma prf_entry_inv : forall n a D, prf_entry @ n @r a ==> Sm D -> exists r, n = Fk prf_nm r /\ D = D_prf r.
Proof.
  intros n a D H; unfold prf_entry in H.
  pose proof (get_par_spec prf_nm n) as Hp.
  destruct (par_of prf_nm n) as [r|] eqn:E; cbn [opt] in Hp; crunch.
  eexists; split; [apply par_of_some; eassumption|reflexivity].
Qed.

Lemma prf_entry_hit : forall r a, prf_entry @ Fk prf_nm r @r a ==> Sm (D_prf r).
Proof.
  intros r a; unfold prf_entry.
  pose proof (get_par_spec prf_nm (Fk prf_nm r)) as Hp; cbn [par_of] in Hp.
  destruct (combination_eq_dec prf_nm prf_nm); [|contradiction]; cbn [opt] in Hp. split2; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Lemma O_prf_inv : forall n D, O_prf @ n @r tp O_prf ==> Sm D -> exists r, n = Fk prf_nm r /\ D = D_prf r.
Proof.
  intros n D H; unfold O_prf in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - inversion E; subst; eapply prf_entry_inv; exact H1.
  - assert (Hn : no_rows @ n @r tp O_prf ==> Lf) by (unfold no_rows; evaluate).
    pose proof (eval_deterministic _ _ H2 _ Hn); discriminate.
Qed.

Lemma O_prf_hit : forall r, O_prf @ Fk prf_nm r @r tp O_prf ==> Sm (D_prf r).
Proof. intros r; unfold O_prf; apply alt_some; [apply prf_entry_hit|]. unfold no_rows; eexists; evaluate. Qed.

Theorem O_prf_sound : ontology_sound O_prf.
Proof. intros n D H. destruct (O_prf_inv n D H) as [r [-> ->]]. apply prf_decl_sound. Qed.

(** ** A value of type Proof[S] proves S, and S holds. *)
Theorem typed_proof_holds : forall v A B N, infer O_prf @ v ==> Sm (Proof (Fk (Fk A B) N)) ->
  exists f X, v = 'tagged[f, prf_name (Fk (Fk A B) N)] /\ infer O_prf @ f ==> Sm ('K1 X) /\
    chkL (dqT X) = Some (Fk (Fk A B) N) /\ holdsS N A B.
Proof.
  intros v A B N H. destruct (no_junk O_prf v _ H) as [f [F [D [-> [Hf [HD HG]]]]]].
  destruct (O_prf_inv _ _ HD) as [r [E ->]]. injection E as <-.
  destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [g [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HG' _ (prf_guard_ok _ F)) as EG.
  destruct F as [|u|[|a1|a1 a2] X]; cbn [pgF] in EG; try discriminate.
  match type of EG with context [combination_eq_dec _ (dqT ?t)] =>
    change (dqT t) with (dqT (qT (Fk (Fk A B) N))) in EG end.
  rewrite dqT_qT in EG.
  destruct (chkL (dqT X)) as [S|] eqn:Ec; cbn [optS] in EG; [|discriminate].
  destruct S as [|s|s1 s2]; try discriminate.
  destruct (combination_eq_dec (Fk s1 s2) (Fk (Fk A B) N)) as [Es|]; cbn [bt] in EG; [|discriminate].
  rewrite Es in Ec.
  destruct (proj1 (chkL_sound_n (csz (dqT X)) (dqT X) (le_n _)) _ Ec) as [A' [B' [N' [K U]]]].
  injection K as -> -> ->.
  exists f, X. split; [reflexivity|]. split; [exact Hf|]. split; [exact Ec|exact U].
Qed.
Print Assumptions typed_proof_holds.

(** ** rev (rev xs) = xs as a value of its own proof type. *)
Definition S_revrev : Combination := Fk (Fk (rev1 (rev1 P0)) P0) sL.
Definition p_revrev : Combination := 'tagged['K1 (qT s_revrev), prf_name S_revrev].

Lemma prf_name_concrete : forall S, concreteb (prf_name S) = true.
Proof. intros S. unfold prf_name. cbn [concreteb label_pair negb andb prf_nm Nat.iter]. apply qT_concrete. Qed.

Theorem rev_rev_is_a_Proof : infer O_prf @ p_revrev ==> Sm (Proof S_revrev).
Proof.
  apply (infer_tag O_prf ('K1 (qT s_revrev)) (prf_name S_revrev) ('K1 (qT s_revrev)) (D_prf (qT S_revrev))).
  - apply concrete_is_self_typed, s_revrev_concrete.
  - apply O_prf_hit.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    replace 'K with (pgF (qT S_revrev) ('K1 (qT s_revrev))) by (vm_compute; reflexivity).
    apply prf_guard_ok.
Qed.
Print Assumptions rev_rev_is_a_Proof.

(** The same certificate is not a proof of xs = rev (rev xs): the guard compares
    statements, not truth. *)
Definition S_revrev' : Combination := Fk (Fk P0 (rev1 (rev1 P0))) sL.
Theorem rev_rev_is_not_a_Proof_of_its_converse : forall f,
  infer O_prf @ f ==> Sm ('K1 (qT s_revrev)) ->
  ~ infer O_prf @ 'tagged[f, prf_name S_revrev'] ==> Sm (Proof S_revrev').
Proof.
  intros f Hf H. unfold S_revrev' in H.
  destruct (typed_proof_holds _ _ _ _ H) as [f' [X [E [Hf' [Ec _]]]]].
  injection E as <-. pose proof (eval_deterministic _ _ Hf _ Hf') as E.
  assert (HX : X = qT s_revrev) by congruence.
  rewrite HX, dqT_qT, s_revrev_ok in Ec. vm_compute in Ec. congruence.
Qed.
Print Assumptions rev_rev_is_not_a_Proof_of_its_converse.
