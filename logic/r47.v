(** * r47 (2026-12-03): Thm over the checker with arities and induction.
    As r44, with the guard running the tree checker of r46: a carrier type
    K1 X is admitted exactly when chkP2 accepts the certificate X.  Every
    typed Thm then carries a certificate whose statement holds (at the
    arity it records); x + 0 = x, proved by induction, is such a Thm. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows.
From Reflect Require Import r28 r42 r43 r45 r46.
Open Scope string_scope.

(** ** Quotation.  Certificates may contain the companion's reserved label
    shape Fk (Sm (Sm Lf)) (Fk Lf _) (a term list beginning x0, 0), so they
    are not concrete.  The carrier holds a quoted certificate instead, in
    which every fork has a fork on its left; the guard unquotes it. *)
Fixpoint qT (c : Combination) : Combination :=
  match c with Lf => Lf | Sm u => Sm (qT u) | Fk u v => Fk (Fk (qT u) (qT v)) Lf end.
Fixpoint dqT (c : Combination) : Combination :=
  match c with Lf => Lf | Sm u => Sm (dqT u) | Fk (Fk a b) _ => Fk (dqT a) (dqT b) | Fk _ _ => Lf end.
Lemma dqT_qT : forall c, dqT (qT c) = c.
Proof. induction c; cbn; congruence. Qed.
Lemma qT_concrete : forall c, concreteb (qT c) = true.
Proof.
  assert (L : forall x v, label_pair x (qT v) = false)
    by (intros x [| |a b]; cbn [qT]; repeat (destruct x as [|x|]; try reflexivity)).
  induction c as [|u IH|u IHu v IHv]; cbn [qT concreteb]; auto. rewrite L, IHu, IHv. reflexivity.
Qed.

Definition dq_body : Combination := Eval cbv in to_tree
  (star "rec" (star "x" (case3 (Ref "x") (Val Lf) "u" (sm (Ref "rec" @@ Ref "u"))
     "a" "b" (case3 (Ref "a") (Val Lf) "u" (Val Lf) "c" "d" (fk (Ref "rec" @@ Ref "c") (Ref "rec" @@ Ref "d")))))).
Definition dqP : Combination := Z dq_body.
Lemma dqP_ok_n : forall n X, csz X <= n -> dqP @ X ==> dqT X.
Proof.
  induction n as [|n IH]; intros X Hs; [destruct X; cbn in Hs; lia|].
  destruct X as [|u|[|a1|c d] b]; cbn [dqT]; unfold dqP; apply Z_unfold; fold dqP; unfold dq_body;
  cbn [csz] in Hs; evaluate2;
  repeat first [apply IH; cbn [csz]; lia | progress evaluate2].
Qed.
Lemma dqP_ok : forall X, dqP @ X ==> dqT X.
Proof. intros X. exact (dqP_ok_n _ X (le_n _)). Qed.

Definition thm_nm : Combination := Nat.iter 50 Sm Lf.
Definition Thm : Combination := 'label[thm_nm].

(** The guard: K1 X is admitted when the checker's answer on X is not a leaf. *)
Definition thm_guard : Combination := Eval cbv -[chkP2 dqP] in to_tree (star "F"
  (case3 (Ref "F") (Val 'KI) "u" (Val 'KI) "a" "X"
     (case3 (Ref "a")
        (case3 (Val chkP2 @@ fk (Val Lf) (Val dqP @@ Ref "X")) (Val 'KI) "u" (Val 'K) "x" "y" (Val 'K))
        "u" (Val 'KI) "x" "y" (Val 'KI)))).
Definition thm_elim : Combination := 'K1 ('K1 ('K1 Lf)).
Definition D_thm : Combination := thm_guard '* thm_elim.
Definition O_thm : Combination := rows [(thm_nm, D_thm)].

Definition gF (F : Combination) : Combination :=
  match F with Fk Lf X => match optS (chk2 (dqT X)) with Lf => 'KI | _ => 'K end | _ => 'KI end.
Lemma thm_guard_ok : forall F, thm_guard @ F ==> gF F.
Proof.
  intros [|u|a X]; [unfold thm_guard; evaluate2; repeat first [eassumption | progress evaluate2]|unfold thm_guard; evaluate2; repeat first [eassumption | progress evaluate2]|].
  destruct a as [|u|a1 a2]; cbn [gF]; [|unfold thm_guard; evaluate2; repeat first [eassumption | progress evaluate2]..].
  pose proof (chkP2_ok (dqT X)) as K. pose proof (dqP_ok X) as K2.
  destruct (optS (chk2 (dqT X))) as [|s|s1 s2] eqn:E; unfold thm_guard; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

(** ** The declaration is sound: its eliminator refuses everything. *)
Lemma thm_elim_refuses : forall n a U, thm_elim @ n @r a @r U ==> Lf.
Proof. intros. unfold thm_elim. evaluate2; repeat first [eassumption | progress evaluate2]. Qed.

Lemma thm_decl_sound : forall O, decl_sound O thm_nm D_thm.
Proof.
  intros O. apply decl_sound_by_typing_values. intros C U V _ HE.
  destruct (appl_inv _ _ _ _ HE) as [p [Hp Hq]].
  destruct (appl_inv _ _ _ _ Hp) as [p2 [Hp2 Hq2]].
  destruct (app2_inv _ _ _ _ Hp2) as [p3 [Hp3 Hq3]].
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
    chk2 (dqT X) = Some (Fk (Fk A B) N) /\ holdsN N A B.
Proof.
  intros v H. destruct (no_junk O_thm v thm_nm H) as [f [F [D [-> [Hf [HD HG]]]]]].
  destruct (O_thm_lookup _ _ HD) as [_ ->].
  destruct (app2_inv _ _ _ _ HG) as [g [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HG' _ (thm_guard_ok F)) as EG.
  destruct F as [|u|[|a1|a1 a2] X]; cbn [gF] in EG; try discriminate.
  destruct (chk2 (dqT X)) as [S|] eqn:Ec; cbn [optS] in EG; [|discriminate].
  destruct (proj1 (chk2_sound_n (csz (dqT X)) (dqT X) (le_n _)) S Ec) as [A [B [N [-> U]]]].
  exists f, X, A, B, N. split; [reflexivity|]. split; [exact Hf|]. split; [exact Ec|exact U].
Qed.
Print Assumptions typed_thm_holds.

(** ** A theorem of type Thm: x + 0 = x, by induction, as a tagged value. *)
Lemma c_xplus0_concrete : concreteb ('K1 (qT c_xplus0)) = true. Proof. cbn [concreteb label_pair negb andb]. apply qT_concrete. Qed.
Lemma c_xplus0_checks : gF ('K1 (qT c_xplus0)) = 'K. Proof. vm_compute. reflexivity. Qed.

Theorem xplus0_is_a_Thm : infer O_thm @ 'tagged['K1 (qT c_xplus0), thm_nm] ==> Sm Thm.
Proof.
  apply (infer_tag O_thm ('K1 (qT c_xplus0)) thm_nm ('K1 (qT c_xplus0)) D_thm).
  - apply concrete_is_self_typed, c_xplus0_concrete.
  - pose proof (rows_spec [(thm_nm, D_thm)] thm_nm (tp O_thm)) as R. cbn [lookup] in R.
    destruct (combination_eq_dec thm_nm thm_nm) as [_|n]; [exact R|contradiction].
  - eapply app2; [apply guard_of_pair|]. rewrite <- c_xplus0_checks. apply thm_guard_ok.
Qed.
Print Assumptions xplus0_is_a_Thm.

(** The induction with base and step swapped is rejected, so a value
    carrying it has no type Thm. *)
Definition c_swapped : Combination := cInd c_step c_base P0 P0 Hs psZ.
Theorem swapped_has_no_type : forall f, infer O_thm @ f ==> Sm ('K1 (qT c_swapped)) ->
  ~ infer O_thm @ 'tagged[f, thm_nm] ==> Sm Thm.
Proof.
  intros f Hf H. destruct (typed_thm_holds _ H) as [f' [X [A [B [N [E [Hf' [Ec _]]]]]]]].
  injection E as <-. pose proof (eval_deterministic _ _ Hf _ Hf') as E. injection E as <-.
  vm_compute in Ec. discriminate.
Qed.
