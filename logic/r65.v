(** * r65 (2026-12-03): symmetry as a typed program over proof types.
    sym_prf is a value of an abstract type (a generic constructor, as the
    companion's gen_prepend).  Applied to a value of type Proof[A = B at N]
    it returns a value of type Proof[B = A at N]: its eliminator computes
    that type from the argument's type, reading the statement from the
    type's name.  At run time its carrier reads the certificate and the
    name from the argument and builds the symmetry certificate and the
    swapped name. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r48 r49 r51 r53 r54 r57 r59 r60 r61 r62 r63 r64.
Open Scope string_scope.

(** ** Quotation as a tree program *)
Definition q_body : Combination := Eval cbv in to_tree
  (star "rec" (star "x" (case3 (Ref "x") (Val Lf) "u" (sm (Ref "rec" @@ Ref "u"))
     "a" "b" (fk (fk (Ref "rec" @@ Ref "a") (Ref "rec" @@ Ref "b")) (Val Lf))))).
Definition qP : Combination := Z q_body.
Lemma qP_ok_n : forall n X, csz X <= n -> qP @ X ==> qT X.
Proof.
  induction n as [|n IH]; intros X Hs; [destruct X; cbn in Hs; lia|].
  destruct X as [|u|a b]; cbn [qT]; unfold qP; apply Z_unfold; fold qP; unfold q_body;
  cbn [csz] in Hs; evaluate2;
  repeat first [apply IH; cbn [csz]; lia | progress evaluate2].
Qed.
Lemma qP_ok : forall X, qP @ X ==> qT X.
Proof. intros X. exact (qP_ok_n _ X (le_n _)). Qed.

(** ** The swapped name: the quoted statement B = A at N, from the quoted A = B at N. *)
Definition swS (s : Combination) : Combination :=
  Fk (Fk (BigStep.functions.right_of (BigStep.functions.left_of s)) (BigStep.functions.left_of (BigStep.functions.left_of s)))
     (BigStep.functions.right_of s).
Definition swn (r : Combination) : Combination := qT (swS (dqT r)).

Definition swn_prog : Combination := Eval cbv -[qP dqP get_l get_r] in to_tree (star "r"
  (Val qP @@ (star "s" (fk (fk (Val get_r @@ (Val get_l @@ Ref "s")) (Val get_l @@ (Val get_l @@ Ref "s")))
                         (Val get_r @@ Ref "s"))
               @@ (Val dqP @@ Ref "r")))).

Local Opaque qP dqP get_l get_r equal chkLP get_par.

Lemma swn_ok : forall r, swn_prog @ r ==> swn r.
Proof.
  intros r. unfold swn, swS. pose proof (dqP_ok r) as D. set (s := dqT r) in *.
  pose proof (get_l_spec s) as L1. pose proof (get_l_spec (BigStep.functions.left_of s)) as L2.
  pose proof (get_r_spec s) as R1. pose proof (get_r_spec (BigStep.functions.left_of s)) as R2.
  pose proof (qP_ok (Fk (Fk (BigStep.functions.right_of (BigStep.functions.left_of s))
                            (BigStep.functions.left_of (BigStep.functions.left_of s))) (BigStep.functions.right_of s))) as Q.
  unfold swn_prog. evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

(** ** The carrier: v = tagged[K1 x, Fk prf_nm r]  |->  tagged[K1 (Fk (Fk K x) Lf), Fk prf_nm (swn r)].
    v @ Lf is x (a tagged value applies its carrier, and K1 x returns x);
    the fourth right projection of v is r. *)
Definition R4 (t : Term) : Term := Val get_r @@ (Val get_r @@ (Val get_r @@ (Val get_r @@ t))).
Definition symc : Combination := Eval cbv -[swn_prog get_r prf_nm] in to_tree (star "v"
  (BigStep.updates.tagger_t (fk (Val prf_nm) (Val swn_prog @@ R4 (Ref "v")))
     @@ fk (Val Lf) (fk (fk (Val (Sm Lf)) (Ref "v" @@ Val Lf)) (Val Lf)))).

Local Opaque swn_prog.

Lemma symc_eval : forall x r,
  symc @ 'tagged['K1 x, Fk prf_nm r] ==> 'tagged['K1 (Fk (Fk (Sm Lf) x) Lf), Fk prf_nm (swn r)].
Proof.
  intros x r.
  pose proof (get_r_spec ('tagged['K1 x, Fk prf_nm r])) as R1; cbn [BigStep.functions.right_of] in R1.
  pose proof (get_r_spec ('S2['K, 'K1 (Fk prf_nm r)])) as R2; cbn [BigStep.functions.right_of] in R2.
  pose proof (get_r_spec ('K1 (Fk prf_nm r))) as R3; cbn [BigStep.functions.right_of] in R3.
  pose proof (get_r_spec (Fk prf_nm r)) as R4'; cbn [BigStep.functions.right_of] in R4'.
  pose proof (swn_ok r) as S.
  unfold symc. evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

(** ** The eliminator: at U = label[Fk prf_nm r], the type label[Fk prf_nm (swn r)]; else no type. *)
Definition R3 (t : Term) : Term := Val get_r @@ (Val get_r @@ (Val get_r @@ t)).
Definition sym_elim : Combination := Eval cbv -[equal swn_prog get_r prf_nm] in to_tree
  (star "n" (star "a" (star "U"
    (Val equal @@ Ref "U" @@ BigStep.updates.lab (fk (Val prf_nm) (R3 (Ref "U")))
       @@ (Val Lf @@ BigStep.updates.lab (fk (Val prf_nm) (Val swn_prog @@ R3 (Ref "U"))))
       @@ Val Lf)))).

Definition R3c (U : Combination) : Combination :=
  BigStep.functions.right_of (BigStep.functions.right_of (BigStep.functions.right_of U)).
Definition symE (U : Combination) : Combination :=
  if combination_eq_dec U ('label[Fk prf_nm (R3c U)]) then Sm ('label[Fk prf_nm (swn (R3c U))]) else Lf.

Lemma sym_elim_ok : forall n a U, sym_elim @ n @r a @r U ==> symE U.
Proof.
  intros n a U.
  pose proof (get_r_spec U) as G1. pose proof (get_r_spec (BigStep.functions.right_of U)) as G2.
  pose proof (get_r_spec (BigStep.functions.right_of (BigStep.functions.right_of U))) as G3.
  pose proof (swn_ok (R3c U)) as S. unfold R3c in S.
  pose proof (equal_bt U ('label[Fk prf_nm (R3c U)])) as E. unfold R3c in E.
  destruct (appl_inv _ _ _ _ E) as [w [E1 E2]].
  unfold symE, R3c. destruct (combination_eq_dec U _); cbn [bt] in E2;
  unfold sym_elim; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Definition sym_nm : Combination := Nat.iter 52 Sm Lf.
Definition D_sym : Combination := guard1 symc '* sym_elim.
Definition sym_prf : Combination := 'tagged[symc, sym_nm].

Lemma symc_concrete : concreteb symc = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Values of proof types, at any ontology that declares the family *)
Section Proofs.
Variable O : Combination.
Hypothesis HO : forall r D, O @ Fk prf_nm r @r tp O ==> Sm D -> D = D_prf r.
Hypothesis HA : forall r, O @ Fk prf_nm r @r tp O ==> Sm (D_prf r).
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

Lemma proof_inv : forall v r, v : 'label[Fk prf_nm r] ->
  exists x X A B N, v = 'tagged['K1 x, Fk prf_nm r] /\ x : X /\
    chkL (dqT X) = Some (Fk (Fk A B) N) /\ dqT r = Fk (Fk A B) N.
Proof.
  intros v r H. destruct (no_junk O v _ H) as [f [F [D [-> [Hf [HD HG]]]]]].
  rewrite (HO _ _ HD) in HG.
  destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [g [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HG' _ (prf_guard_ok r F)) as EG.
  destruct F as [|u|[|a1|a1 a2] X]; cbn [pgF] in EG; try discriminate.
  destruct (chkL (dqT X)) as [S|] eqn:Ec; cbn [optS] in EG; [|discriminate].
  destruct S as [|s|s1 s2]; try discriminate.
  destruct (combination_eq_dec (Fk s1 s2) (dqT r)) as [Es|]; cbn [bt] in EG; [|discriminate].
  destruct (proj1 (chkL_sound_n (csz (dqT X)) (dqT X) (le_n _)) _ Ec) as [A [B [N [K _]]]].
  destruct (type_Fk_inv O _ _ _ Hf) as [[n' E]|[u1 [u2 [-> [_ [Hu1 [Hu2 _]]]]]]]; [discriminate|].
  apply (type_Lf_inv O) in Hu1. subst u1.
  exists u2, X, A, B, N. rewrite <- Es, K. rewrite K in Ec. auto.
Qed.

Theorem sym_decl_sound : decl_sound O sym_nm D_sym.
Proof using HO HA.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec symc C)) as E.
  destruct (combination_eq_dec symc C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O) in Hc; [subst c|exact symc_concrete].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (sym_elim_ok _ _ U)) as EU.
  unfold symE in EU. destruct (combination_eq_dec U _) as [HU|]; [|discriminate].
  injection EU as ->. set (r := R3c U) in *. rewrite HU in Hv.
  destruct (proof_inv v r Hv) as [x [X [A [B [N [-> [Hx [Ec Er]]]]]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (symc_eval x r)) as ->.
  set (X' := Fk (Fk (Sm Lf) X) Lf).
  assert (Hg2 : pgF (swn r) ('K1 X') = 'K).
  { unfold X', pgF. cbn [dqT]. cbn [chkL]. rewrite Ec. cbn [optS].
    unfold swn. rewrite dqT_qT, Er. cbn [swS BigStep.functions.left_of BigStep.functions.right_of].
    destruct (combination_eq_dec _ _) as [|n]; [reflexivity|contradiction]. }
  apply (infer_tag O _ _ ('K1 X') (D_prf (swn r))); [ |apply HA|].
  - apply infer_fork with (U1 := Lf) (U2 := X'); [reflexivity|apply infer_leaf| |reflexivity].
    apply infer_fork with (U1 := Fk (Sm Lf) X) (U2 := Lf); [reflexivity| |apply infer_leaf|reflexivity].
    apply infer_fork with (U1 := Sm Lf) (U2 := X); [reflexivity|apply infer_stem, infer_leaf|exact Hx|reflexivity].
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    pose proof (prf_guard_ok (swn r) ('K1 X')) as G. rewrite Hg2 in G. exact G.
Qed.
End Proofs.

(** ** An ontology with the family and sym *)
Definition O_sym : Combination := alt prf_entry (rows [(sym_nm, D_sym)]).

Lemma prf_entry_miss : forall n a, par_of prf_nm n = None -> prf_entry @ n @r a ==> Lf.
Proof.
  intros n a H; unfold prf_entry.
  pose proof (get_par_spec prf_nm n) as Hp; rewrite H in Hp; cbn [opt] in Hp.
  split2; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Lemma O_sym_prf : forall r, O_sym @ Fk prf_nm r @r tp O_sym ==> Sm (D_prf r).
Proof.
  intros r; unfold O_sym; apply alt_some; [apply prf_entry_hit|].
  pose proof (rows_spec [(sym_nm, D_sym)] (Fk prf_nm r) Lf) as R.
  destruct (appl_inv _ _ _ _ R) as [p [Hp _]]. eexists; exact Hp.
Qed.

Lemma O_sym_sym : O_sym @ sym_nm @r tp O_sym ==> Sm D_sym.
Proof.
  unfold O_sym; apply alt_none; [apply prf_entry_miss; reflexivity|].
  pose proof (rows_spec [(sym_nm, D_sym)] sym_nm (tp O_sym)) as R. cbn [lookup] in R.
  destruct (combination_eq_dec sym_nm sym_nm) as [_|n]; [exact R|contradiction].
Qed.

Lemma O_sym_inv : forall n D, O_sym @ n @r tp O_sym ==> Sm D ->
  (exists r, n = Fk prf_nm r /\ D = D_prf r) \/ (n = sym_nm /\ D = D_sym).
Proof.
  intros n D H; unfold O_sym in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - inversion E; subst; left; eapply prf_entry_inv; exact H1.
  - right. pose proof (eval_deterministic _ _ H2 _ (rows_spec _ n _)) as E. cbn [lookup] in E.
    destruct (combination_eq_dec sym_nm n) as [<-|]; cbn [opt] in E; [inversion E; auto|discriminate].
Qed.

Lemma O_sym_HO : forall r D, O_sym @ Fk prf_nm r @r tp O_sym ==> Sm D -> D = D_prf r.
Proof.
  intros r D H. destruct (O_sym_inv _ _ H) as [[r' [E ->]]|[E _]]; [injection E as <-; reflexivity|discriminate].
Qed.

Theorem O_sym_sound : ontology_sound O_sym.
Proof.
  intros n D H. destruct (O_sym_inv n D H) as [[r [-> ->]]|[-> ->]].
  - apply prf_decl_sound.
  - apply sym_decl_sound; [exact O_sym_HO|exact O_sym_prf].
Qed.
Print Assumptions O_sym_sound.

(** ** The type of sym: from Proof[A = B at N] to Proof[B = A at N]. *)
Theorem sym_type : forall A B N,
  tp O_sym @ 'label[sym_nm] @r Proof (Fk (Fk A B) N) ==> Sm (Proof (Fk (Fk B A) N)).
Proof.
  intros A B N. eapply tp_abs; [exact O_sym_sym|]. apply elim_of_fwd.
  pose proof (sym_elim_ok sym_nm (tp O_sym) (Proof (Fk (Fk A B) N))) as E.
  unfold symE, R3c, Proof, prf_name in E. cbn [BigStep.functions.right_of] in E.
  destruct (combination_eq_dec _ _) as [_|n]; [|contradiction].
  unfold swn in E. rewrite dqT_qT in E. exact E.
Qed.
Print Assumptions sym_type.

Lemma sym_typed : infer O_sym @ sym_prf ==> Sm ('label[sym_nm]).
Proof.
  apply (infer_tag O_sym symc sym_nm symc D_sym); [apply concrete_is_self_typed, symc_concrete|exact O_sym_sym|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec symc symc) as G. destruct (combination_eq_dec symc symc); [exact G|contradiction].
Qed.

(** rev (rev xs) = xs, in the new ontology. *)
Lemma p_revrev_typed : infer O_sym @ p_revrev ==> Sm (Proof S_revrev).
Proof.
  apply (infer_tag O_sym ('K1 (qT s_revrev)) (prf_name S_revrev) ('K1 (qT s_revrev)) (D_prf (qT S_revrev))).
  - apply concrete_is_self_typed, s_revrev_concrete.
  - apply O_sym_prf.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    pose proof (prf_guard_ok (qT S_revrev) ('K1 (qT s_revrev))) as G.
    replace (pgF (qT S_revrev) ('K1 (qT s_revrev))) with 'K in G by (vm_compute; reflexivity). exact G.
Qed.

(** ** sym applied to the proof of rev (rev xs) = xs is a typed expression of type
    Proof[xs = rev (rev xs)], and its value has that type. *)
Theorem sym_rev_rev_typed : infer_expression O_sym @ (sym_prf @ p_revrev) ==> Sm (Proof S_revrev').
Proof.
  eapply ie_fork; [apply ie_stem, sym_typed|apply ie_stem, p_revrev_typed|].
  unfold S_revrev, S_revrev'. apply sym_type.
Qed.
Print Assumptions sym_rev_rev_typed.

Theorem sym_rev_rev_value : exists w, sym_prf @ p_revrev ==> w /\ infer O_sym @ w ==> Sm (Proof S_revrev').
Proof.
  eexists. split.
  - unfold sym_prf, p_revrev, prf_name. apply tagged_eval, symc_eval.
  - eapply (tp_sound O_sym O_sym_sound); [apply sym_typed|apply p_revrev_typed| |].
    + unfold S_revrev, S_revrev'. apply sym_type.
    + unfold sym_prf, p_revrev, prf_name. apply tagged_eval, symc_eval.
Qed.
Print Assumptions sym_rev_rev_value.
