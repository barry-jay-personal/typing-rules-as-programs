(** * r77 (2026-12-04): Thm and Proof[S] over the boolean checker (r76).
    As r63 and r64, with the guards running chkBP and statements read by
    holdsB, at signatures that may contain booleans.  b && tt = b, found by
    the search of r74, is a typed ThmB and a value of its own proof type;
    an instance putting a list for the boolean b is refused; and the false
    statement not b = b has no proof at all. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r48 r49 r51 r53 r54 r57 r59 r60 r61 r62 r73 r74 r75 r76.
Open Scope string_scope.

(** Quotation qT / dqP as in r47. *)
Definition thmB_nm : Combination := Nat.iter 52 Sm Lf.
Definition ThmB : Combination := 'label[thmB_nm].

(** The guard: K1 X is admitted when the checker's answer on X is not a leaf. *)
Definition thmB_guard : Combination := Eval cbv -[chkBP dqP] in to_tree (star "F"
  (case3 (Ref "F") (Val 'KI) "u" (Val 'KI) "a" "X"
     (case3 (Ref "a")
        (case3 (Val chkBP @@ fk (Val Lf) (Val dqP @@ Ref "X")) (Val 'KI) "u" (Val 'K) "x" "y" (Val 'K))
        "u" (Val 'KI) "x" "y" (Val 'KI)))).
Definition D_thmB : Combination := thmB_guard '* thm_elim.
Definition O_thmB : Combination := rows [(thmB_nm, D_thmB)].

Definition gFB (F : Combination) : Combination :=
  match F with Fk Lf X => match optS (chkB (dqT X)) with Lf => 'KI | _ => 'K end | _ => 'KI end.
Lemma thmB_guard_ok : forall F, thmB_guard @ F ==> gFB F.
Proof.
  intros [|u|a X]; [unfold thmB_guard; evaluate2; repeat first [eassumption | progress evaluate2]|unfold thmB_guard; evaluate2; repeat first [eassumption | progress evaluate2]|].
  destruct a as [|u|a1 a2]; cbn [gFB]; [|unfold thmB_guard; evaluate2; repeat first [eassumption | progress evaluate2]..].
  pose proof (chkBP_ok (dqT X)) as K. pose proof (dqP_ok X) as K2.
  destruct (optS (chkB (dqT X))) as [|s|s1 s2] eqn:E; unfold thmB_guard; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

(** ** The declaration is sound: its eliminator refuses everything. *)
Lemma thm_elim_refuses : forall n a U, thm_elim @ n @r a @r U ==> Lf.
Proof. intros. unfold thm_elim. evaluate2; repeat first [eassumption | progress evaluate2]. Qed.

Lemma thmB_decl_sound : forall O, decl_sound O thmB_nm D_thmB.
Proof.
  intros O. apply decl_sound_by_typing_values. intros C U V _ HE.
  destruct (appl_inv _ _ _ _ HE) as [p [Hp Hq]].
  destruct (appl_inv _ _ _ _ Hp) as [p2 [Hp2 Hq2]].
  destruct (BigStep.typing.app2_inv _ _ _ _ Hp2) as [p3 [Hp3 Hq3]].
  pose proof (eval_deterministic _ _ Hp3 _ (elim_of_pair _ _)) as ->.
  assert (E1 : thm_elim @ thmB_nm ==> 'K1 ('K1 Lf)) by (unfold thm_elim; evaluate).
  pose proof (eval_deterministic _ _ Hq3 _ E1) as ->.
  assert (E2 : ('K1 ('K1 Lf)) @ tp O ==> 'K1 Lf) by evaluate.
  pose proof (eval_deterministic _ _ Hq2 _ E2) as ->.
  assert (E3 : ('K1 Lf) @ U ==> Lf) by evaluate.
  pose proof (eval_deterministic _ _ Hq _ E3). discriminate.
Qed.

Lemma O_thmB_lookup : forall n D, O_thmB @ n @r tp O_thmB ==> Sm D -> n = thmB_nm /\ D = D_thmB.
Proof.
  intros n D H. pose proof (eval_deterministic _ _ H _ (rows_spec [(thmB_nm, D_thmB)] n (tp O_thmB))) as E.
  cbn [lookup] in E. destruct (combination_eq_dec thmB_nm n) as [<-|]; cbn in E; [inversion E; subst; auto|discriminate].
Qed.

Theorem O_thmB_sound : ontology_sound O_thmB.
Proof. intros n D H. destruct (O_thmB_lookup n D H) as [-> ->]. apply thmB_decl_sound. Qed.

(** ** Every value of type ThmB carries a certificate the checker accepts,
    and the statement it proves holds. *)
Theorem typed_thmB_holds : forall v, infer O_thmB @ v ==> Sm ThmB ->
  exists f X A B N, v = 'tagged[f, thmB_nm] /\ infer O_thmB @ f ==> Sm ('K1 X) /\
    chkB (dqT X) = Some (Fk (Fk A B) N) /\ holdsB N A B.
Proof.
  intros v H. destruct (no_junk O_thmB v thmB_nm H) as [f [F [D [-> [Hf [HD HG]]]]]].
  destruct (O_thmB_lookup _ _ HD) as [_ ->].
  destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [g [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HG' _ (thmB_guard_ok F)) as EG.
  destruct F as [|u|[|a1|a1 a2] X]; cbn [gFB] in EG; try discriminate.
  destruct (chkB (dqT X)) as [S|] eqn:Ec; cbn [optS] in EG; [|discriminate].
  destruct (proj1 (chkB_sound_n (csz (dqT X)) (dqT X) (le_n _)) S Ec) as [A [B [N [-> U]]]].
  exists f, X, A, B, N. split; [reflexivity|]. split; [exact Hf|]. split; [exact Ec|exact U].
Qed.

Definition prfB_nm : Combination := Nat.iter 53 Sm Lf.
Definition prfB_name (S : Combination) : Combination := Fk prfB_nm (qT S).
Definition ProofB (S : Combination) : Combination := 'label[prfB_name S].

(** The guard at the name Fk prfB_nm r: K1 X is admitted when the checker's
    answer on the unquoted X is a fork equal to the unquoted r. *)
Definition pgB_prog : Combination := Eval cbv -[chkBP dqP equal] in to_tree (star "r" (star "F"
  (case3 (Ref "F") (Val 'KI) "u" (Val 'KI) "a" "X"
     (case3 (Ref "a")
        (case3 (Val chkBP @@ fk (Val Lf) (Val dqP @@ Ref "X")) (Val 'KI) "u" (Val 'KI) "x" "y"
           (Val equal @@ fk (Ref "x") (Ref "y") @@ (Val dqP @@ Ref "r")))
        "u" (Val 'KI) "x" "y" (Val 'KI))))).
Definition prfB_guard (r : Combination) : Combination := 'wait[pgB_prog, r].
Definition D_prfB (r : Combination) : Combination := prfB_guard r '* thm_elim.

(** The family entry: at a name Fk prfB_nm r, the declaration D_prfB r. *)
Definition prfB_entry : Combination := Eval cbv -[get_par prfB_nm pgB_prog thm_elim] in to_tree
  (star "n" (star "a"
    (''onStem1 (star "r" (Val Lf @@ (''wait[Val pgB_prog, Ref "r"] ''* Val thm_elim)))
       @@ (Val (get_par prfB_nm) @@ Ref "n")))).
Definition O_prfB : Combination := alt prfB_entry no_rows.

Local Opaque equal chkBP dqP get_par.

Definition pgFB (r F : Combination) : Combination :=
  match F with
  | Fk Lf X => match optS (chkB (dqT X)) with
               | Fk x y => bt (if combination_eq_dec (Fk x y) (dqT r) then true else false)
               | _ => 'KI end
  | _ => 'KI end.

Lemma prfB_guard_ok : forall r F, prfB_guard r @ F ==> pgFB r F.
Proof.
  intros r F. unfold prfB_guard. apply wait_eval.
  destruct F as [|u|a X]; [unfold pgB_prog; evaluate2; repeat first [eassumption | progress evaluate2]|unfold pgB_prog; evaluate2; repeat first [eassumption | progress evaluate2]|].
  destruct a as [|u|a1 a2]; cbn [pgFB]; [|unfold pgB_prog; evaluate2; repeat first [eassumption | progress evaluate2]..].
  pose proof (chkBP_ok (dqT X)) as K. pose proof (dqP_ok X) as K2. pose proof (dqP_ok r) as K3.
  destruct (optS (chkB (dqT X))) as [|s|s1 s2] eqn:E;
    [| |pose proof (equal_bt (Fk s1 s2) (dqT r)) as K4; destruct (appl_inv _ _ _ _ K4) as [w [K5 K6]]];
    unfold pgB_prog; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

(** ** The family is sound: every eliminator refuses everything. *)
Lemma prfB_decl_sound : forall O r, decl_sound O (Fk prfB_nm r) (D_prfB r).
Proof.
  intros O r. apply decl_sound_by_typing_values. intros C U V _ HE.
  destruct (appl_inv _ _ _ _ HE) as [p [Hp Hq]].
  destruct (appl_inv _ _ _ _ Hp) as [p2 [Hp2 Hq2]].
  destruct (BigStep.typing.app2_inv _ _ _ _ Hp2) as [p3 [Hp3 Hq3]].
  pose proof (eval_deterministic _ _ Hp3 _ (elim_of_pair _ _)) as ->.
  assert (E1 : thm_elim @ Fk prfB_nm r ==> 'K1 ('K1 Lf)) by (unfold thm_elim; evaluate).
  pose proof (eval_deterministic _ _ Hq3 _ E1) as ->.
  assert (E2 : ('K1 ('K1 Lf)) @ tp O ==> 'K1 Lf) by evaluate.
  pose proof (eval_deterministic _ _ Hq2 _ E2) as ->.
  assert (E3 : ('K1 Lf) @ U ==> Lf) by evaluate.
  pose proof (eval_deterministic _ _ Hq _ E3). discriminate.
Qed.

Lemma prfB_entry_inv : forall n a D, prfB_entry @ n @r a ==> Sm D -> exists r, n = Fk prfB_nm r /\ D = D_prfB r.
Proof.
  intros n a D H; unfold prfB_entry in H.
  pose proof (get_par_spec prfB_nm n) as Hp.
  destruct (par_of prfB_nm n) as [r|] eqn:E; cbn [opt] in Hp; crunch.
  eexists; split; [apply par_of_some; eassumption|reflexivity].
Qed.

Lemma prfB_entry_hit : forall r a, prfB_entry @ Fk prfB_nm r @r a ==> Sm (D_prfB r).
Proof.
  intros r a; unfold prfB_entry.
  pose proof (get_par_spec prfB_nm (Fk prfB_nm r)) as Hp; cbn [par_of] in Hp.
  destruct (combination_eq_dec prfB_nm prfB_nm); [|contradiction]; cbn [opt] in Hp. split2; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Lemma O_prfB_inv : forall n D, O_prfB @ n @r tp O_prfB ==> Sm D -> exists r, n = Fk prfB_nm r /\ D = D_prfB r.
Proof.
  intros n D H; unfold O_prfB in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - inversion E; subst; eapply prfB_entry_inv; exact H1.
  - assert (Hn : no_rows @ n @r tp O_prfB ==> Lf) by (unfold no_rows; evaluate).
    pose proof (eval_deterministic _ _ H2 _ Hn); discriminate.
Qed.

Lemma O_prfB_hit : forall r, O_prfB @ Fk prfB_nm r @r tp O_prfB ==> Sm (D_prfB r).
Proof. intros r; unfold O_prfB; apply alt_some; [apply prfB_entry_hit|]. unfold no_rows; eexists; evaluate. Qed.

Theorem O_prfB_sound : ontology_sound O_prfB.
Proof. intros n D H. destruct (O_prfB_inv n D H) as [r [-> ->]]. apply prfB_decl_sound. Qed.

(** ** A value of type Proof[S] proves S, and S holds. *)
Theorem typed_proofB_holds : forall v A B N, infer O_prfB @ v ==> Sm (ProofB (Fk (Fk A B) N)) ->
  exists f X, v = 'tagged[f, prfB_name (Fk (Fk A B) N)] /\ infer O_prfB @ f ==> Sm ('K1 X) /\
    chkB (dqT X) = Some (Fk (Fk A B) N) /\ holdsB N A B.
Proof.
  intros v A B N H. destruct (no_junk O_prfB v _ H) as [f [F [D [-> [Hf [HD HG]]]]]].
  destruct (O_prfB_inv _ _ HD) as [r [E ->]]. injection E as <-.
  destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [g [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HG' _ (prfB_guard_ok _ F)) as EG.
  destruct F as [|u|[|a1|a1 a2] X]; cbn [pgFB] in EG; try discriminate.
  match type of EG with context [combination_eq_dec _ (dqT ?t)] =>
    change (dqT t) with (dqT (qT (Fk (Fk A B) N))) in EG end.
  rewrite dqT_qT in EG.
  destruct (chkB (dqT X)) as [S|] eqn:Ec; cbn [optS] in EG; [|discriminate].
  destruct S as [|s|s1 s2]; try discriminate.
  destruct (combination_eq_dec (Fk s1 s2) (Fk (Fk A B) N)) as [Es|]; cbn [bt] in EG; [|discriminate].
  rewrite Es in Ec.
  destruct (proj1 (chkB_sound_n (csz (dqT X)) (dqT X) (le_n _)) _ Ec) as [A' [B' [N' [K U]]]].
  injection K as -> -> ->.
  exists f, X. split; [reflexivity|]. split; [exact Hf|]. split; [exact Ec|exact U].
Qed.

(** ** b && tt = b, found by the search, as a ThmB and as a value of its proof type *)
Lemma s_andtt_concrete : concreteb ('K1 (qT s_andtt)) = true. Proof. cbn [concreteb label_pair negb andb]. apply qT_concrete. Qed.
Lemma s_andtt_checks : gFB ('K1 (qT s_andtt)) = 'K. Proof. vm_compute. reflexivity. Qed.

Theorem and_tt_is_a_ThmB : infer O_thmB @ 'tagged['K1 (qT s_andtt), thmB_nm] ==> Sm ThmB.
Proof.
  apply (infer_tag O_thmB ('K1 (qT s_andtt)) thmB_nm ('K1 (qT s_andtt)) D_thmB).
  - apply concrete_is_self_typed, s_andtt_concrete.
  - pose proof (rows_spec [(thmB_nm, D_thmB)] thmB_nm (tp O_thmB)) as R. cbn [lookup] in R.
    destruct (combination_eq_dec thmB_nm thmB_nm) as [_|n]; [exact R|contradiction].
  - eapply BigStep.typing.app2; [apply guard_of_pair|]. rewrite <- s_andtt_checks. apply thmB_guard_ok.
Qed.

(** An instance of b && tt = b putting the empty list for the boolean b is
    rejected by the sort check, so a value carrying it has no type ThmB. *)
Definition c_badinstB : Combination := cInst s_andtt (Fk nilT Lf) sLB.
Theorem badinstB_has_no_type : forall f, infer O_thmB @ f ==> Sm ('K1 (qT c_badinstB)) ->
  ~ infer O_thmB @ 'tagged[f, thmB_nm] ==> Sm ThmB.
Proof.
  intros f Hf H. destruct (typed_thmB_holds _ H) as [f' [X [A [B [N [E [Hf' [Ec _]]]]]]]].
  injection E as <-. pose proof (eval_deterministic _ _ Hf _ Hf') as E. injection E as <-.
  vm_compute in Ec. discriminate.
Qed.

Definition S_andtt : Combination := Fk (Fk (and2 P0 ttT) P0) sB.
Definition p_andtt : Combination := 'tagged['K1 (qT s_andtt), prfB_name S_andtt].

Lemma prfB_name_concrete : forall S, concreteb (prfB_name S) = true.
Proof. intros S. unfold prfB_name. cbn [concreteb label_pair negb andb prfB_nm Nat.iter]. apply qT_concrete. Qed.

Theorem and_tt_is_a_ProofB : infer O_prfB @ p_andtt ==> Sm (ProofB S_andtt).
Proof.
  apply (infer_tag O_prfB ('K1 (qT s_andtt)) (prfB_name S_andtt) ('K1 (qT s_andtt)) (D_prfB (qT S_andtt))).
  - apply concrete_is_self_typed, s_andtt_concrete.
  - apply O_prfB_hit.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    replace 'K with (pgFB (qT S_andtt) ('K1 (qT s_andtt))) by (vm_compute; reflexivity).
    apply prfB_guard_ok.
Qed.

(** not b = b is false at b = tt, so its proof type is empty. *)
Theorem not_b_eq_b_has_no_proof : forall v, ~ infer O_prfB @ v ==> Sm (ProofB (Fk (Fk (not1 P0) P0) sB)).
Proof.
  intros v H. destruct (typed_proofB_holds _ _ _ _ H) as [f [X [_ [_ [_ U]]]]].
  cbn [holdsB sB sigTupB sigOfB tagsOfB tagTB map tupT] in U.
  specialize (U [ttV] ltac:(constructor; [reflexivity|constructor])). vm_compute in U. discriminate.
Qed.

Definition r77_results := (O_thmB_sound, typed_thmB_holds, and_tt_is_a_ThmB, badinstB_has_no_type,
  O_prfB_sound, typed_proofB_holds, and_tt_is_a_ProofB, not_b_eq_b_has_no_proof).
Print Assumptions r77_results.
