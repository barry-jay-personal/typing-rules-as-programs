(** * r63 (2026-12-03): Thm over the list checker (r62).
    As r55, with the guard running chkLP and statements read at signatures
    of sorts.  rev (rev xs) = xs, found by the search (r60), is a typed Thm;
    an instance that puts a number where the lemma has a list is rejected. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r48 r49 r51 r53 r54 r57 r59 r60 r61 r62.
Open Scope string_scope.

(** Quotation qT / dqP as in r47. *)
Definition thm_nm : Combination := Nat.iter 50 Sm Lf.
Definition Thm : Combination := 'label[thm_nm].

(** The guard: K1 X is admitted when the checker's answer on X is not a leaf. *)
Definition thm_guard : Combination := Eval cbv -[chkLP dqP] in to_tree (star "F"
  (case3 (Ref "F") (Val 'KI) "u" (Val 'KI) "a" "X"
     (case3 (Ref "a")
        (case3 (Val chkLP @@ fk (Val Lf) (Val dqP @@ Ref "X")) (Val 'KI) "u" (Val 'K) "x" "y" (Val 'K))
        "u" (Val 'KI) "x" "y" (Val 'KI)))).
Definition thm_elim : Combination := 'K1 ('K1 ('K1 Lf)).
Definition D_thm : Combination := thm_guard '* thm_elim.
Definition O_thm : Combination := rows [(thm_nm, D_thm)].

Definition gF (F : Combination) : Combination :=
  match F with Fk Lf X => match optS (chkL (dqT X)) with Lf => 'KI | _ => 'K end | _ => 'KI end.
Lemma thm_guard_ok : forall F, thm_guard @ F ==> gF F.
Proof.
  intros [|u|a X]; [unfold thm_guard; evaluate2; repeat first [eassumption | progress evaluate2]|unfold thm_guard; evaluate2; repeat first [eassumption | progress evaluate2]|].
  destruct a as [|u|a1 a2]; cbn [gF]; [|unfold thm_guard; evaluate2; repeat first [eassumption | progress evaluate2]..].
  pose proof (chkLP_ok (dqT X)) as K. pose proof (dqP_ok X) as K2.
  destruct (optS (chkL (dqT X))) as [|s|s1 s2] eqn:E; unfold thm_guard; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

(** ** The declaration is sound: its eliminator refuses everything. *)
Lemma thm_elim_refuses : forall n a U, thm_elim @ n @r a @r U ==> Lf.
Proof. intros. unfold thm_elim. evaluate2; repeat first [eassumption | progress evaluate2]. Qed.

Lemma thm_decl_sound : forall O, decl_sound O thm_nm D_thm.
Proof.
  intros O. apply decl_sound_by_typing_values. intros C U V _ HE.
  destruct (appl_inv _ _ _ _ HE) as [p [Hp Hq]].
  destruct (appl_inv _ _ _ _ Hp) as [p2 [Hp2 Hq2]].
  destruct (BigStep.typing.app2_inv _ _ _ _ Hp2) as [p3 [Hp3 Hq3]].
  pose proof (eval_deterministic _ _ Hp3 _ (elim_of_pair _ _)) as ->.
  assert (E1 : thm_elim @ thm_nm ==> 'K1 ('K1 Lf)) by (unfold thm_elim; evaluate).
  pose proof (eval_deterministic _ _ Hq3 _ E1) as ->.
  assert (E2 : ('K1 ('K1 Lf)) @ tp O ==> 'K1 Lf) by evaluate.
  pose proof (eval_deterministic _ _ Hq2 _ E2) as ->.
  assert (E3 : ('K1 Lf) @ U ==> Lf) by evaluate.
  pose proof (eval_deterministic _ _ Hq _ E3). discriminate.
Qed.

Lemma O_thm_lookup : forall n D, O_thm @ n @r tp O_thm ==> Sm D -> n = thm_nm /\ D = D_thm.
Proof.
  intros n D H. pose proof (eval_deterministic _ _ H _ (rows_spec [(thm_nm, D_thm)] n (tp O_thm))) as E.
  cbn [lookup] in E. destruct (combination_eq_dec thm_nm n) as [<-|]; cbn in E; [inversion E; subst; auto|discriminate].
Qed.

Theorem O_thm_sound : ontology_sound O_thm.
Proof. intros n D H. destruct (O_thm_lookup n D H) as [-> ->]. apply thm_decl_sound. Qed.

(** ** Every value of type Thm carries a certificate the checker accepts,
    and the statement it proves holds. *)
Theorem typed_thm_holds : forall v, infer O_thm @ v ==> Sm Thm ->
  exists f X A B N, v = 'tagged[f, thm_nm] /\ infer O_thm @ f ==> Sm ('K1 X) /\
    chkL (dqT X) = Some (Fk (Fk A B) N) /\ holdsS N A B.
Proof.
  intros v H. destruct (no_junk O_thm v thm_nm H) as [f [F [D [-> [Hf [HD HG]]]]]].
  destruct (O_thm_lookup _ _ HD) as [_ ->].
  destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [g [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HG' _ (thm_guard_ok F)) as EG.
  destruct F as [|u|[|a1|a1 a2] X]; cbn [gF] in EG; try discriminate.
  destruct (chkL (dqT X)) as [S|] eqn:Ec; cbn [optS] in EG; [|discriminate].
  destruct (proj1 (chkL_sound_n (csz (dqT X)) (dqT X) (le_n _)) S Ec) as [A [B [N [-> U]]]].
  exists f, X, A, B, N. split; [reflexivity|]. split; [exact Hf|]. split; [exact Ec|exact U].
Qed.
Print Assumptions typed_thm_holds.

(** ** A theorem of type Thm: rev (rev xs) = xs, found by the search, as a tagged value. *)
Lemma s_revrev_concrete : concreteb ('K1 (qT s_revrev)) = true. Proof. cbn [concreteb label_pair negb andb]. apply qT_concrete. Qed.
Lemma s_revrev_checks : gF ('K1 (qT s_revrev)) = 'K. Proof. vm_compute. reflexivity. Qed.

Theorem rev_rev_is_a_Thm : infer O_thm @ 'tagged['K1 (qT s_revrev), thm_nm] ==> Sm Thm.
Proof.
  apply (infer_tag O_thm ('K1 (qT s_revrev)) thm_nm ('K1 (qT s_revrev)) D_thm).
  - apply concrete_is_self_typed, s_revrev_concrete.
  - pose proof (rows_spec [(thm_nm, D_thm)] thm_nm (tp O_thm)) as R. cbn [lookup] in R.
    destruct (combination_eq_dec thm_nm thm_nm) as [_|n]; [exact R|contradiction].
  - eapply BigStep.typing.app2; [apply guard_of_pair|]. rewrite <- s_revrev_checks. apply thm_guard_ok.
Qed.
Print Assumptions rev_rev_is_a_Thm.

(** An instance of rev (rev xs) = xs that puts the number 0 for the list xs is
    rejected by the sort check, so a value carrying it has no type Thm. *)
Definition c_badinst : Combination := cInst s_revrev (Fk Lf Lf) sL.
Theorem badinst_has_no_type : forall f, infer O_thm @ f ==> Sm ('K1 (qT c_badinst)) ->
  ~ infer O_thm @ 'tagged[f, thm_nm] ==> Sm Thm.
Proof.
  intros f Hf H. destruct (typed_thm_holds _ H) as [f' [X [A [B [N [E [Hf' [Ec _]]]]]]]].
  injection E as <-. pose proof (eval_deterministic _ _ Hf _ Hf') as E. injection E as <-.
  vm_compute in Ec. discriminate.
Qed.
