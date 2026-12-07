(** * r66 (2026-12-03): transitivity as a typed program over proof types.
    trans_prf takes a pair of proofs.  Its eliminator reads the two
    statements A = B at N and B2 = D at N2 from the names of the pair's
    component types; when B at N is B2 at N2 it returns Proof[A = D at N],
    and otherwise it refuses.  Its carrier builds the transitivity
    certificate from the two certificates, under the name of A = D at N. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r48 r49 r51 r53 r54 r57 r59 r60 r61 r62 r63 r64 r65.
Open Scope string_scope.

Local Notation L := BigStep.functions.left_of.
Local Notation R := BigStep.functions.right_of.

(** ** The name of A = D at N, from the quoted names of A = B at N and B2 = D at N2. *)
Definition trnS (r1 r2 : Combination) : option Combination :=
  let s1 := dqT r1 in let s2 := dqT r2 in
  if combination_eq_dec (Fk (R (L s1)) (R s1)) (Fk (L (L s2)) (R s2))
  then Some (qT (Fk (Fk (L (L s1)) (R (L s2))) (R s1))) else None.

Local Opaque qP dqP get_l get_r equal chkLP get_par swn_prog.

Definition trn_prog : Combination := Eval cbv -[qP dqP get_l get_r equal] in to_tree (star "r1" (star "r2"
  (star "s1" (star "s2"
     (Val equal @@ fk (Val get_r @@ (Val get_l @@ Ref "s1")) (Val get_r @@ Ref "s1")
                @@ fk (Val get_l @@ (Val get_l @@ Ref "s2")) (Val get_r @@ Ref "s2")
        @@ sm (Val qP @@ fk (fk (Val get_l @@ (Val get_l @@ Ref "s1")) (Val get_r @@ (Val get_l @@ Ref "s2")))
                            (Val get_r @@ Ref "s1"))
        @@ Val Lf))
   @@ (Val dqP @@ Ref "r1") @@ (Val dqP @@ Ref "r2")))).

Lemma trn_ok : forall r1 r2, trn_prog @ r1 @r r2 ==> opt (trnS r1 r2).
Proof.
  intros r1 r2. unfold trnS. pose proof (dqP_ok r1) as D1. pose proof (dqP_ok r2) as D2.
  set (s1 := dqT r1) in *. set (s2 := dqT r2) in *.
  pose proof (get_l_spec s1) as A1. pose proof (get_l_spec (L s1)) as A2. pose proof (get_r_spec s1) as A3.
  pose proof (get_r_spec (L s1)) as A4. pose proof (get_l_spec s2) as B1. pose proof (get_l_spec (L s2)) as B2.
  pose proof (get_r_spec s2) as B3. pose proof (get_r_spec (L s2)) as B4.
  pose proof (qP_ok (Fk (Fk (L (L s1)) (R (L s2))) (R s1))) as Q.
  pose proof (equal_bt (Fk (R (L s1)) (R s1)) (Fk (L (L s2)) (R s2))) as E.
  destruct (appl_inv _ _ _ _ E) as [w [E1 E2]].
  destruct (combination_eq_dec _ _); cbn [bt opt] in *;
  unfold trn_prog; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.
Local Opaque trn_prog.

(** ** The carrier: (tagged[K1 x1, Fk prf_nm r1], tagged[K1 x2, Fk prf_nm r2])
    |-> tagged[K1 (quoted cTrans x1 x2), Fk prf_nm nm] when trnS r1 r2 = Some nm. *)
Definition trc : Combination := Eval cbv -[trn_prog get_r prf_nm] in to_tree (star "v"
  (star "p" (star "q"
     (''onStem1 (star "m" (BigStep.updates.tagger_t (fk (Val prf_nm) (Ref "m"))
          @@ fk (Val Lf) (fk (fk (Val (tg 3)) (fk (fk (Ref "p" @@ Val Lf) (Ref "q" @@ Val Lf)) (Val Lf))) (Val Lf))))
       @@ (Val trn_prog @@ R4 (Ref "p") @@ R4 (Ref "q"))))
   @@ (Val 'fst @@ Ref "v") @@ (Val 'snd @@ Ref "v"))).

Definition Xtr (x1 x2 : Combination) : Combination := Fk (Fk (tg 3) (Fk (Fk x1 x2) Lf)) Lf.

Lemma trc_eval : forall x1 r1 x2 r2 nm, trnS r1 r2 = Some nm ->
  trc @ ('tagged['K1 x1, Fk prf_nm r1] '* 'tagged['K1 x2, Fk prf_nm r2]) ==> 'tagged['K1 (Xtr x1 x2), Fk prf_nm nm].
Proof.
  intros x1 r1 x2 r2 nm H.
  pose proof (fst_pair ('tagged['K1 x1, Fk prf_nm r1]) ('tagged['K1 x2, Fk prf_nm r2])) as F1.
  pose proof (snd_pair ('tagged['K1 x1, Fk prf_nm r1]) ('tagged['K1 x2, Fk prf_nm r2])) as F2.
  pose proof (trn_ok r1 r2) as T. rewrite H in T. cbn [opt] in T. destruct (appl_inv _ _ _ _ T) as [t0 [T1 T2]].
  pose proof (get_r_spec ('tagged['K1 x1, Fk prf_nm r1])) as G1; cbn [R] in G1.
  pose proof (get_r_spec ('S2['K, 'K1 (Fk prf_nm r1)])) as G2; cbn [R] in G2.
  pose proof (get_r_spec ('K1 (Fk prf_nm r1))) as G3; cbn [R] in G3.
  pose proof (get_r_spec (Fk prf_nm r1)) as G4; cbn [R] in G4.
  pose proof (get_r_spec ('tagged['K1 x2, Fk prf_nm r2])) as H1; cbn [R] in H1.
  pose proof (get_r_spec ('S2['K, 'K1 (Fk prf_nm r2)])) as H2; cbn [R] in H2.
  pose proof (get_r_spec ('K1 (Fk prf_nm r2))) as H3; cbn [R] in H3.
  pose proof (get_r_spec (Fk prf_nm r2)) as H4; cbn [R] in H4.
  unfold trc, Xtr. evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

(** ** The eliminator: at U = Proof-label[r1] * Proof-label[r2] with trnS r1 r2 = Some nm,
    the type label[Fk prf_nm nm]; otherwise no type. *)
Definition PU1 (U : Combination) : Combination :=
  R (R (match L U with Sm P => P | _ => Lf end)).
Definition PU2 (U : Combination) : Combination := R (R U).

Definition get_s : Combination := 'triage[Lf, 'I, 'K1 ('K1 Lf)].
Lemma get_s_spec : forall t, get_s @ t ==> match t with Sm P => P | _ => Lf end.
Proof. intros [|t|a b]; unfold get_s; evaluate. Qed.
Local Opaque get_s.

Definition XU1 : Term := R3 (Val get_r @@ (Val get_r @@ (Val get_s @@ (Val get_l @@ Ref "U")))).
Definition XU2 : Term := R3 (Val get_r @@ (Val get_r @@ Ref "U")).
Definition tr_elim : Combination := Eval cbv -[equal trn_prog get_r get_l get_s prf_nm] in to_tree
  (star "n" (star "a" (star "U"
    (star "r1" (star "r2" (star "t"
      (Val equal @@ Ref "U" @@ (BigStep.updates.lab (fk (Val prf_nm) (Ref "r1")) ''* BigStep.updates.lab (fk (Val prf_nm) (Ref "r2")))
         @@ (''onStem1 (star "m" (sm (BigStep.updates.lab (fk (Val prf_nm) (Ref "m"))))) @@ Ref "t")
         @@ Val Lf)))
     @@ XU1 @@ XU2 @@ (Val trn_prog @@ XU1 @@ XU2))))).

Definition trE (U : Combination) : Combination :=
  let r1 := R3c (PU1 U) in let r2 := R3c (PU2 U) in
  if combination_eq_dec U ('label[Fk prf_nm r1] '* 'label[Fk prf_nm r2])
  then match trnS r1 r2 with Some nm => Sm ('label[Fk prf_nm nm]) | None => Lf end
  else Lf.

Lemma tr_elim_ok : forall n a U, tr_elim @ n @r a @r U ==> trE U.
Proof.
  intros n a U. unfold trE, PU1, PU2, R3c.
  set (P := match L U with Sm P => P | _ => Lf end).
  pose proof (get_l_spec U) as A1. pose proof (get_s_spec (L U)) as A2. fold P in A2.
  pose proof (get_r_spec P) as A3. pose proof (get_r_spec (R P)) as A4.
  pose proof (get_r_spec (R (R P))) as A5. pose proof (get_r_spec (R (R (R P)))) as A6.
  pose proof (get_r_spec (R (R (R (R P))))) as A7.
  pose proof (get_r_spec U) as B3. pose proof (get_r_spec (R U)) as B4.
  pose proof (get_r_spec (R (R U))) as B5. pose proof (get_r_spec (R (R (R U)))) as B6.
  pose proof (get_r_spec (R (R (R (R U))))) as B7.
  set (r1 := R (R (R (R (R P))))). set (r2 := R (R (R (R (R U))))).
  pose proof (trn_ok r1 r2) as T. destruct (appl_inv _ _ _ _ T) as [t0 [T1 T2]].
  pose proof (equal_bt U ('label[Fk prf_nm r1] '* 'label[Fk prf_nm r2])) as E.
  destruct (appl_inv _ _ _ _ E) as [w [E1 E2]].
  destruct (combination_eq_dec _ _); cbn [bt] in E2;
  destruct (trnS r1 r2) eqn:Et; cbn [opt] in T2 |- *;
  unfold tr_elim; evaluate2; repeat first [eassumption | progress cbn [opt] | progress evaluate2].
Qed.
Local Opaque tr_elim.

Definition trans_nm : Combination := Nat.iter 53 Sm Lf.
Definition D_trans : Combination := guard1 trc '* tr_elim.
Definition trans_prf : Combination := 'tagged[trc, trans_nm].

Lemma trc_concrete : concreteb trc = true.
Proof. vm_compute. reflexivity. Qed.

(** A certificate type accepted by the checker is a quoted fork. *)
Lemma accepted_fork : forall X S, chkL (dqT X) = Some S -> exists a b c, X = Fk (Fk a b) c.
Proof. intros [|u|[|u|a b] c] S H; cbn [dqT chkL] in H; try discriminate; eauto. Qed.

Lemma chk_trans : forall C1 C2 A B D N, chkL C1 = Some (Fk (Fk A B) N) -> chkL C2 = Some (Fk (Fk B D) N) ->
  chkL (Fk (tg 3) (Fk C1 C2)) = Some (Fk (Fk A D) N).
Proof.
  intros C1 C2 A B D N H1 H2. cbn [chkL tg Nat.iter]. rewrite H1, H2. unfold ceqT.
  destruct (combination_eq_dec (Fk B N) (Fk B N)) as [_|n]; [reflexivity|contradiction].
Qed.

Section Trans.
Variable O : Combination.
Hypothesis HO : forall r D, O @ Fk prf_nm r @r tp O ==> Sm D -> D = D_prf r.
Hypothesis HA : forall r, O @ Fk prf_nm r @r tp O ==> Sm (D_prf r).
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

Lemma fork_value : forall x a b c, x : Fk (Fk a b) c -> exists y z, x = Fk y z /\ y : Fk a b /\ z : c.
Proof.
  intros x a b c H. destruct (type_Fk_inv O _ _ _ H) as [[n E]|[u1 [u2 [-> [_ [H1 [H2 _]]]]]]]; [discriminate|eauto].
Qed.

Theorem trans_decl_sound : decl_sound O trans_nm D_trans.
Proof using HO HA.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec trc C)) as E.
  destruct (combination_eq_dec trc C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O) in Hc; [subst c|exact trc_concrete].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (tr_elim_ok _ _ U)) as EU.
  unfold trE in EU. set (r1 := R3c (PU1 U)) in *. set (r2 := R3c (PU2 U)) in *.
  destruct (combination_eq_dec U _) as [HU|]; [|discriminate].
  destruct (trnS r1 r2) as [nm|] eqn:Et; [|discriminate]. injection EU as ->.
  rewrite HU in Hv. destruct (pair_type_inv O v _ _ Hv) as [v1 [v2 [-> [Hv1 Hv2]]]].
  destruct (proof_inv O HO v1 r1 Hv1) as [x1 [X1 [A [B [N [-> [Hx1 [Ec1 Er1]]]]]]]].
  destruct (proof_inv O HO v2 r2 Hv2) as [x2 [X2 [B2 [D [N2 [-> [Hx2 [Ec2 Er2]]]]]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (trc_eval x1 r1 x2 r2 nm Et)) as ->.
  unfold trnS in Et. rewrite Er1, Er2 in Et. cbn [L R] in Et.
  destruct (combination_eq_dec (Fk B N) (Fk B2 N2)) as [EB|]; [|discriminate].
  injection Et as <-. injection EB as <- <-.
  destruct (accepted_fork X1 _ Ec1) as [a1 [b1 [c1 ->]]].
  destruct (fork_value x1 a1 b1 c1 Hx1) as [y1 [z1 [-> _]]].
  set (X' := Fk (Fk (tg 3) (Fk (Fk (Fk (Fk a1 b1) c1) X2) Lf)) Lf).
  assert (Hg2 : pgF (qT (Fk (Fk A D) N)) ('K1 X') = 'K).
  { cbn [pgF].
    replace (dqT X') with (Fk (tg 3) (Fk (dqT (Fk (Fk a1 b1) c1)) (dqT X2))) by reflexivity.
    rewrite (chk_trans _ _ _ _ _ _ Ec1 Ec2). cbn [optS]. rewrite dqT_qT.
    destruct (combination_eq_dec _ _) as [|n]; [reflexivity|contradiction]. }
  apply (infer_tag O _ _ ('K1 X') (D_prf (qT (Fk (Fk A D) N)))); [ |apply HA|].
  - unfold Xtr, X'.
    apply infer_fork with (U1 := Lf) (U2 := Fk (Fk (tg 3) (Fk (Fk (Fk (Fk a1 b1) c1) X2) Lf)) Lf); [reflexivity|apply infer_leaf| |reflexivity].
    apply infer_fork with (U1 := Fk (tg 3) (Fk (Fk (Fk (Fk a1 b1) c1) X2) Lf)) (U2 := Lf); [reflexivity| |apply infer_leaf|reflexivity].
    apply infer_fork with (U1 := tg 3) (U2 := Fk (Fk (Fk (Fk a1 b1) c1) X2) Lf); [reflexivity| | |reflexivity].
    + apply concrete_is_self_typed; reflexivity.
    + apply infer_fork with (U1 := Fk (Fk (Fk a1 b1) c1) X2) (U2 := Lf); [reflexivity| |apply infer_leaf|reflexivity].
      apply infer_fork with (U1 := Fk (Fk a1 b1) c1) (U2 := X2); [reflexivity|exact Hx1|exact Hx2|reflexivity].
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    pose proof (prf_guard_ok (qT (Fk (Fk A D) N)) ('K1 X')) as G. rewrite Hg2 in G. exact G.
Qed.
End Trans.

(** ** An ontology with the family, sym and trans *)
Definition O_tr : Combination := alt prf_entry (rows [(sym_nm, D_sym); (trans_nm, D_trans)]).

Lemma O_tr_prf : forall r, O_tr @ Fk prf_nm r @r tp O_tr ==> Sm (D_prf r).
Proof.
  intros r; unfold O_tr; apply alt_some; [apply prf_entry_hit|].
  pose proof (rows_spec [(sym_nm, D_sym); (trans_nm, D_trans)] (Fk prf_nm r) Lf) as Rr.
  destruct (appl_inv _ _ _ _ Rr) as [p [Hp _]]. eexists; exact Hp.
Qed.

Lemma O_tr_row : forall n D, lookup [(sym_nm, D_sym); (trans_nm, D_trans)] n = Some D ->
  O_tr @ n @r tp O_tr ==> Sm D.
Proof.
  intros n D H. unfold O_tr; apply alt_none.
  - apply prf_entry_miss. cbn [lookup] in H.
    destruct (combination_eq_dec sym_nm n) as [<-|]; [reflexivity|].
    destruct (combination_eq_dec trans_nm n) as [<-|]; [reflexivity|discriminate].
  - pose proof (rows_spec [(sym_nm, D_sym); (trans_nm, D_trans)] n (tp O_tr)) as Rr. rewrite H in Rr. exact Rr.
Qed.

Lemma O_tr_inv : forall n D, O_tr @ n @r tp O_tr ==> Sm D ->
  (exists r, n = Fk prf_nm r /\ D = D_prf r) \/ (n = sym_nm /\ D = D_sym) \/ (n = trans_nm /\ D = D_trans).
Proof.
  intros n D H; unfold O_tr in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - inversion E; subst; left; eapply prf_entry_inv; exact H1.
  - right. pose proof (eval_deterministic _ _ H2 _ (rows_spec _ n _)) as E. cbn [lookup] in E.
    destruct (combination_eq_dec sym_nm n) as [<-|]; cbn [opt] in E; [inversion E; auto|].
    destruct (combination_eq_dec trans_nm n) as [<-|]; cbn [opt] in E; [inversion E; auto|discriminate].
Qed.

Lemma O_tr_HO : forall r D, O_tr @ Fk prf_nm r @r tp O_tr ==> Sm D -> D = D_prf r.
Proof.
  intros r D H. destruct (O_tr_inv _ _ H) as [[r' [E ->]]|[[E _]|[E _]]]; [injection E as <-; reflexivity|discriminate|discriminate].
Qed.

Theorem O_tr_sound : ontology_sound O_tr.
Proof.
  intros n D H. destruct (O_tr_inv n D H) as [[r [-> ->]]|[[-> ->]|[-> ->]]].
  - apply prf_decl_sound.
  - apply sym_decl_sound; [exact O_tr_HO|exact O_tr_prf].
  - apply trans_decl_sound; [exact O_tr_HO|exact O_tr_prf].
Qed.
Print Assumptions O_tr_sound.

(** ** The types of sym and trans in O_tr *)
Lemma O_tr_sym : O_tr @ sym_nm @r tp O_tr ==> Sm D_sym.
Proof. apply O_tr_row. reflexivity. Qed.
Lemma O_tr_trans : O_tr @ trans_nm @r tp O_tr ==> Sm D_trans.
Proof. apply O_tr_row. cbn [lookup]. destruct (combination_eq_dec sym_nm trans_nm); [discriminate|].
  destruct (combination_eq_dec trans_nm trans_nm); [reflexivity|contradiction]. Qed.

Theorem trans_type : forall A B D N,
  tp O_tr @ 'label[trans_nm] @r (Proof (Fk (Fk A B) N) '* Proof (Fk (Fk B D) N)) ==> Sm (Proof (Fk (Fk A D) N)).
Proof.
  intros A B D N. eapply tp_abs; [exact O_tr_trans|]. apply elim_of_fwd.
  pose proof (tr_elim_ok trans_nm (tp O_tr) (Proof (Fk (Fk A B) N) '* Proof (Fk (Fk B D) N))) as E.
  unfold trE, PU1, PU2, R3c, Proof, prf_name in E. cbn [L R] in E.
  destruct (combination_eq_dec _ _) as [_|n]; [|contradiction].
  unfold trnS in E. rewrite !dqT_qT in E. cbn [L R] in E.
  destruct (combination_eq_dec _ _) as [_|n]; [exact E|contradiction].
Qed.
Print Assumptions trans_type.

(** Mismatched middles are refused: the pair of two proofs of rev (rev xs) = xs has no
    transitive composite. *)
Theorem trans_mismatch :
  tp O_tr @ 'label[trans_nm] @r (Proof S_revrev '* Proof S_revrev) ==> Lf.
Proof.
  eapply tp_abs; [exact O_tr_trans|]. apply elim_of_fwd.
  pose proof (tr_elim_ok trans_nm (tp O_tr) (Proof S_revrev '* Proof S_revrev)) as E.
  replace (trE (Proof S_revrev '* Proof S_revrev)) with Lf in E by (vm_compute; reflexivity). exact E.
Qed.

Theorem sym_type_tr : forall A B N,
  tp O_tr @ 'label[sym_nm] @r Proof (Fk (Fk A B) N) ==> Sm (Proof (Fk (Fk B A) N)).
Proof.
  intros A B N. eapply tp_abs; [exact O_tr_sym|]. apply elim_of_fwd.
  pose proof (sym_elim_ok sym_nm (tp O_tr) (Proof (Fk (Fk A B) N))) as E.
  unfold symE, R3c, Proof, prf_name in E. cbn [L R] in E.
  destruct (combination_eq_dec _ _) as [_|n]; [|contradiction].
  unfold swn in E. rewrite dqT_qT in E. exact E.
Qed.

(** ** trans (sym p, p) : Proof[xs = xs], for p the proof of rev (rev xs) = xs. *)
Definition S_xsxs : Combination := Fk (Fk P0 P0) sL.

Lemma prf_typed_tr : forall c S, gF ('K1 (qT c)) = 'K -> chkL c = Some S ->
  infer O_tr @ 'tagged['K1 (qT c), prf_name S] ==> Sm (Proof S).
Proof.
  intros c S _ Hc.
  apply (infer_tag O_tr ('K1 (qT c)) (prf_name S) ('K1 (qT c)) (D_prf (qT S))).
  - apply concrete_is_self_typed. cbn [concreteb label_pair negb andb]. apply qT_concrete.
  - apply O_tr_prf.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    pose proof (prf_guard_ok (qT S) ('K1 (qT c))) as G.
    replace (pgF (qT S) ('K1 (qT c))) with 'K in G; [exact G|].
    cbn [pgF]. rewrite dqT_qT, Hc. destruct (chkL_sound_n (csz c) c (le_n _)) as [K _].
    destruct (K S Hc) as [A [B [N [-> _]]]]. cbn [optS]. rewrite dqT_qT.
    destruct (combination_eq_dec _ _) as [|n]; [reflexivity|contradiction].
Qed.

Lemma sym_typed_tr : infer O_tr @ sym_prf ==> Sm ('label[sym_nm]).
Proof.
  apply (infer_tag O_tr symc sym_nm symc D_sym); [apply concrete_is_self_typed, symc_concrete|exact O_tr_sym|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec symc symc) as G. destruct (combination_eq_dec symc symc); [exact G|contradiction].
Qed.
Lemma trans_typed : infer O_tr @ trans_prf ==> Sm ('label[trans_nm]).
Proof.
  apply (infer_tag O_tr trc trans_nm trc D_trans); [apply concrete_is_self_typed, trc_concrete|exact O_tr_trans|].
  eapply BigStep.typing.app2; [apply guard_of_pair|].
  pose proof (guard1_spec trc trc) as G. destruct (combination_eq_dec trc trc); [exact G|contradiction].
Qed.

Theorem trans_sym_rev_rev : exists w1 w,
  sym_prf @ p_revrev ==> w1 /\ trans_prf @ (w1 '* p_revrev) ==> w /\ infer O_tr @ w ==> Sm (Proof S_xsxs).
Proof.
  assert (Hp : infer O_tr @ p_revrev ==> Sm (Proof S_revrev))
    by (apply prf_typed_tr with (c := s_revrev); [vm_compute; reflexivity|exact s_revrev_ok]).
  assert (E1 : sym_prf @ p_revrev ==> 'tagged['K1 (Fk (Fk (Sm Lf) (qT s_revrev)) Lf), Fk prf_nm (swn (qT S_revrev))])
    by (unfold sym_prf, p_revrev, prf_name; apply tagged_eval, symc_eval).
  assert (H1 : infer O_tr @ 'tagged['K1 (Fk (Fk (Sm Lf) (qT s_revrev)) Lf), Fk prf_nm (swn (qT S_revrev))] ==> Sm (Proof S_revrev')).
  { eapply (tp_sound O_tr O_tr_sound); [apply sym_typed_tr|exact Hp| |exact E1].
    unfold S_revrev, S_revrev'. apply sym_type_tr. }
  assert (Et : trnS (swn (qT S_revrev)) (qT S_revrev) = Some (qT S_xsxs)) by (vm_compute; reflexivity).
  eexists _, _. split; [exact E1|]. split.
  - unfold trans_prf. apply tagged_eval, trc_eval. exact Et.
  - eapply (tp_sound O_tr O_tr_sound); [apply trans_typed|apply pair_typed; [exact H1|exact Hp]| |].
    + unfold S_revrev', S_revrev, S_xsxs. apply (trans_type P0 (rev1 (rev1 P0)) P0 sL).
    + unfold trans_prf. apply tagged_eval, trc_eval. exact Et.
Qed.
Print Assumptions trans_sym_rev_rev.
