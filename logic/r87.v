(** * r87 (2026-12-04): the boolean proof family under a fresh name, with
    symmetry and transitivity over it.
    The family ProofB of r77 (guard running chkBP) is re-declared under the
    name pB_nm = Sm^90 Lf, so that it does not clash with the names of r65-r67.
    Over it: symmetry (r78's program, name 91) and transitivity (r66's
    program re-targeted at chkB, name 92).  Each declaration is proved sound at
    any ontology that declares the family (hypotheses HO, HA), as r65-r67 and
    r78 do.  r88 adds list induction and instances; r89 assembles the one
    ontology proof_ontology. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r48 r49 r51 r53 r54 r57 r59 r60 r61 r62 r63 r64 r65 r66
  r73 r74 r75 r76 r77 r82.
Open Scope string_scope.

Local Notation L := BigStep.functions.left_of.
Local Notation R := BigStep.functions.right_of.

(** ** The family, under the name 90 *)
Definition pB_nm : Combination := Nat.iter 90 Sm Lf.
Definition pB_name (S : Combination) : Combination := Fk pB_nm (qT S).
Definition ProofB (S : Combination) : Combination := 'label[pB_name S].

Definition pB_entry : Combination := Eval cbv -[get_par pB_nm pgB_prog thm_elim] in to_tree
  (star "n" (star "a"
    (''onStem1 (star "r" (Val Lf @@ (''wait[Val pgB_prog, Ref "r"] ''* Val thm_elim)))
       @@ (Val (get_par pB_nm) @@ Ref "n")))).

Local Opaque qP dqP get_l get_r get_s equal chkBP get_par swn_prog trn_prog.

Lemma pB_entry_inv : forall n a D, pB_entry @ n @r a ==> Sm D -> exists r, n = Fk pB_nm r /\ D = D_prfB r.
Proof.
  intros n a D H; unfold pB_entry in H.
  pose proof (get_par_spec pB_nm n) as Hp.
  destruct (par_of pB_nm n) as [r|] eqn:E; cbn [opt] in Hp; crunch.
  eexists; split; [apply par_of_some; eassumption|reflexivity].
Qed.

Lemma pB_entry_hit : forall r a, pB_entry @ Fk pB_nm r @r a ==> Sm (D_prfB r).
Proof.
  intros r a; unfold pB_entry.
  pose proof (get_par_spec pB_nm (Fk pB_nm r)) as Hp; cbn [par_of] in Hp.
  destruct (combination_eq_dec pB_nm pB_nm); [|contradiction]; cbn [opt] in Hp.
  split2; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Lemma pB_entry_miss : forall n a, par_of pB_nm n = None -> pB_entry @ n @r a ==> Lf.
Proof.
  intros n a H; unfold pB_entry.
  pose proof (get_par_spec pB_nm n) as Hp; rewrite H in Hp; cbn [opt] in Hp.
  split2; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

(** Every member of the family refuses all arguments (thm_elim), so is sound. *)
Lemma pB_decl_sound : forall O r, decl_sound O (Fk pB_nm r) (D_prfB r).
Proof. intros O r. unfold D_prfB. apply refusing_decl_sound. Qed.

Lemma pB_name_concrete : forall S, concreteb (pB_name S) = true.
Proof. intros S. unfold pB_name. cbn [concreteb label_pair negb andb pB_nm Nat.iter]. apply qT_concrete. Qed.

(** A certificate accepted by chkB is a quoted fork. *)
Lemma accepted_forkB : forall X S, chkB (dqT X) = Some S -> exists a b c, X = Fk (Fk a b) c.
Proof. intros [|u|[|u|a b] c] S H; cbn [dqT chkB] in H; try discriminate; eauto. Qed.

(** ** Symmetry (r78), under the name 91 *)
Definition symcB : Combination := Eval cbv -[swn_prog get_r pB_nm] in to_tree (star "v"
  (BigStep.updates.tagger_t (fk (Val pB_nm) (Val swn_prog @@ R4 (Ref "v")))
     @@ fk (Val Lf) (fk (fk (Val (Sm Lf)) (Ref "v" @@ Val Lf)) (Val Lf)))).

Lemma symcB_eval : forall x r,
  symcB @ 'tagged['K1 x, Fk pB_nm r] ==> 'tagged['K1 (Fk (Fk (Sm Lf) x) Lf), Fk pB_nm (swn r)].
Proof.
  intros x r.
  pose proof (get_r_spec ('tagged['K1 x, Fk pB_nm r])) as R1; cbn [R] in R1.
  pose proof (get_r_spec ('S2['K, 'K1 (Fk pB_nm r)])) as R2; cbn [R] in R2.
  pose proof (get_r_spec ('K1 (Fk pB_nm r))) as R3'; cbn [R] in R3'.
  pose proof (get_r_spec (Fk pB_nm r)) as R4'; cbn [R] in R4'.
  pose proof (swn_ok r) as S.
  unfold symcB. evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Definition sym_elimB : Combination := Eval cbv -[equal swn_prog get_r pB_nm] in to_tree
  (star "n" (star "a" (star "U"
    (Val equal @@ Ref "U" @@ BigStep.updates.lab (fk (Val pB_nm) (R3 (Ref "U")))
       @@ (Val Lf @@ BigStep.updates.lab (fk (Val pB_nm) (Val swn_prog @@ R3 (Ref "U"))))
       @@ Val Lf)))).

Definition symEB (U : Combination) : Combination :=
  if combination_eq_dec U ('label[Fk pB_nm (R3c U)]) then Sm ('label[Fk pB_nm (swn (R3c U))]) else Lf.

Lemma sym_elimB_ok : forall n a U, sym_elimB @ n @r a @r U ==> symEB U.
Proof.
  intros n a U.
  pose proof (get_r_spec U) as G1. pose proof (get_r_spec (R U)) as G2.
  pose proof (get_r_spec (R (R U))) as G3.
  pose proof (swn_ok (R3c U)) as S. unfold R3c in S.
  pose proof (equal_bt U ('label[Fk pB_nm (R3c U)])) as E. unfold R3c in E.
  destruct (appl_inv _ _ _ _ E) as [w [E1 E2]].
  unfold symEB, R3c. destruct (combination_eq_dec U _); cbn [bt] in E2;
  unfold sym_elimB; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Definition symB_nm : Combination := Nat.iter 91 Sm Lf.
Definition D_symB : Combination := guard1 symcB '* sym_elimB.
Definition symB_prf : Combination := 'tagged[symcB, symB_nm].

Lemma symcB_concrete : concreteb symcB = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Transitivity (r66 at chkB), under the name 92 *)
Definition trcB : Combination := Eval cbv -[trn_prog get_r pB_nm] in to_tree (star "v"
  (star "p" (star "q"
     (''onStem1 (star "m" (BigStep.updates.tagger_t (fk (Val pB_nm) (Ref "m"))
          @@ fk (Val Lf) (fk (fk (Val (tg 3)) (fk (fk (Ref "p" @@ Val Lf) (Ref "q" @@ Val Lf)) (Val Lf))) (Val Lf))))
       @@ (Val trn_prog @@ R4 (Ref "p") @@ R4 (Ref "q"))))
   @@ (Val 'fst @@ Ref "v") @@ (Val 'snd @@ Ref "v"))).

Lemma trcB_eval : forall x1 r1 x2 r2 nm, trnS r1 r2 = Some nm ->
  trcB @ ('tagged['K1 x1, Fk pB_nm r1] '* 'tagged['K1 x2, Fk pB_nm r2]) ==> 'tagged['K1 (Xtr x1 x2), Fk pB_nm nm].
Proof.
  intros x1 r1 x2 r2 nm H.
  pose proof (fst_pair ('tagged['K1 x1, Fk pB_nm r1]) ('tagged['K1 x2, Fk pB_nm r2])) as F1.
  pose proof (snd_pair ('tagged['K1 x1, Fk pB_nm r1]) ('tagged['K1 x2, Fk pB_nm r2])) as F2.
  pose proof (trn_ok r1 r2) as T. rewrite H in T. cbn [opt] in T. destruct (appl_inv _ _ _ _ T) as [t0 [T1 T2]].
  pose proof (get_r_spec ('tagged['K1 x1, Fk pB_nm r1])) as G1; cbn [R] in G1.
  pose proof (get_r_spec ('S2['K, 'K1 (Fk pB_nm r1)])) as G2; cbn [R] in G2.
  pose proof (get_r_spec ('K1 (Fk pB_nm r1))) as G3; cbn [R] in G3.
  pose proof (get_r_spec (Fk pB_nm r1)) as G4; cbn [R] in G4.
  pose proof (get_r_spec ('tagged['K1 x2, Fk pB_nm r2])) as H1; cbn [R] in H1.
  pose proof (get_r_spec ('S2['K, 'K1 (Fk pB_nm r2)])) as H2; cbn [R] in H2.
  pose proof (get_r_spec ('K1 (Fk pB_nm r2))) as H3; cbn [R] in H3.
  pose proof (get_r_spec (Fk pB_nm r2)) as H4; cbn [R] in H4.
  unfold trcB, Xtr. evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Definition tr_elimB : Combination := Eval cbv -[equal trn_prog get_r get_l get_s pB_nm] in to_tree
  (star "n" (star "a" (star "U"
    (star "r1" (star "r2" (star "t"
      (Val equal @@ Ref "U" @@ (BigStep.updates.lab (fk (Val pB_nm) (Ref "r1")) ''* BigStep.updates.lab (fk (Val pB_nm) (Ref "r2")))
         @@ (''onStem1 (star "m" (sm (BigStep.updates.lab (fk (Val pB_nm) (Ref "m"))))) @@ Ref "t")
         @@ Val Lf)))
     @@ XU1 @@ XU2 @@ (Val trn_prog @@ XU1 @@ XU2))))).

Definition trEB (U : Combination) : Combination :=
  let r1 := R3c (PU1 U) in let r2 := R3c (PU2 U) in
  if combination_eq_dec U ('label[Fk pB_nm r1] '* 'label[Fk pB_nm r2])
  then match trnS r1 r2 with Some nm => Sm ('label[Fk pB_nm nm]) | None => Lf end
  else Lf.

Lemma tr_elimB_ok : forall n a U, tr_elimB @ n @r a @r U ==> trEB U.
Proof.
  intros n a U. unfold trEB, PU1, PU2, R3c.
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
  pose proof (equal_bt U ('label[Fk pB_nm r1] '* 'label[Fk pB_nm r2])) as E.
  destruct (appl_inv _ _ _ _ E) as [w [E1 E2]].
  destruct (combination_eq_dec _ _); cbn [bt] in E2;
  destruct (trnS r1 r2) eqn:Et; cbn [opt] in T2 |- *;
  unfold tr_elimB; evaluate2; repeat first [eassumption | progress cbn [opt] | progress evaluate2].
Qed.

Definition trB_nm : Combination := Nat.iter 92 Sm Lf.
Definition D_trB : Combination := guard1 trcB '* tr_elimB.
Definition trB_prf : Combination := 'tagged[trcB, trB_nm].

Lemma trcB_concrete : concreteb trcB = true.
Proof. vm_compute. reflexivity. Qed.

Lemma chkB_trans3 : forall X Y A B D N, chkB X = Some (Fk (Fk A B) N) -> chkB Y = Some (Fk (Fk B D) N) ->
  chkB (Fk (tg 3) (Fk X Y)) = Some (Fk (Fk A D) N).
Proof.
  intros X Y A B D N H1 H2. change (tg 3) with (Sm (Sm (Sm Lf))). cbn [chkB]. rewrite H1, H2. unfold ceqT.
  destruct (combination_eq_dec (Fk B N) (Fk B N)) as [_|n]; [reflexivity|contradiction].
Qed.

Local Opaque tr_elimB sym_elimB.

(** ** Values of the family and soundness of sym and trans, at any ontology that
    declares the family *)
Section PB.
Variable O : Combination.
Hypothesis HO : forall r D, O @ Fk pB_nm r @r tp O ==> Sm D -> D = D_prfB r.
Hypothesis HA : forall r, O @ Fk pB_nm r @r tp O ==> Sm (D_prfB r).
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

Lemma proofB_inv : forall v r, v : 'label[Fk pB_nm r] ->
  exists x X A B N, v = 'tagged['K1 x, Fk pB_nm r] /\ x : X /\
    chkB (dqT X) = Some (Fk (Fk A B) N) /\ dqT r = Fk (Fk A B) N.
Proof using HO.
  intros v r H. destruct (no_junk O v _ H) as [f [F [D [-> [Hf [HD HG]]]]]].
  rewrite (HO _ _ HD) in HG.
  destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [g [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HG' _ (prfB_guard_ok r F)) as EG.
  destruct F as [|u|[|a1|a1 a2] X]; cbn [pgFB] in EG; try discriminate.
  destruct (chkB (dqT X)) as [S|] eqn:Ec; cbn [optS] in EG; [|discriminate].
  destruct S as [|s|s1 s2]; try discriminate.
  destruct (combination_eq_dec (Fk s1 s2) (dqT r)) as [Es|]; cbn [bt] in EG; [|discriminate].
  destruct (proj1 (chkB_sound_n (csz (dqT X)) (dqT X) (le_n _)) _ Ec) as [A [B [N [K _]]]].
  destruct (type_Fk_inv O _ _ _ Hf) as [[n' E]|[u1 [u2 [-> [_ [Hu1 [Hu2 _]]]]]]]; [discriminate|].
  apply (type_Lf_inv O) in Hu1. subst u1.
  exists u2, X, A, B, N. rewrite <- Es, K. rewrite K in Ec. auto.
Qed.

(** A value of ProofB[A = B at N] carries a certificate chkB accepts for that
    statement, and the statement holds. *)
Theorem typed_proofB_holds_O : forall v A B N, v : ProofB (Fk (Fk A B) N) ->
  exists x X, v = 'tagged['K1 x, pB_name (Fk (Fk A B) N)] /\ x : X /\
    chkB (dqT X) = Some (Fk (Fk A B) N) /\ holdsB N A B.
Proof using HO.
  intros v A B N H. unfold ProofB, pB_name in H.
  destruct (proofB_inv v _ H) as [x [X [A' [B' [N' [-> [Hx [Ec Er]]]]]]]].
  rewrite dqT_qT in Er. rewrite <- Er in Ec.
  destruct (proj1 (chkB_sound_n (csz (dqT X)) (dqT X) (le_n _)) _ Ec) as [A1 [B1 [N1 [K U]]]].
  injection K as -> -> ->.
  exists x, X. split; [reflexivity|]. split; [exact Hx|]. split; [exact Ec|exact U].
Qed.

(** A certificate accepted by chkB, quoted and tagged, is a value of its proof type. *)
Lemma prfB_typed_O : forall c S, chkB c = Some S -> 'tagged['K1 (qT c), pB_name S] : ProofB S.
Proof using HA.
  intros c S Hc.
  apply (infer_tag O ('K1 (qT c)) (pB_name S) ('K1 (qT c)) (D_prfB (qT S))).
  - apply concrete_is_self_typed. cbn [concreteb label_pair negb andb]. apply qT_concrete.
  - apply HA.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    pose proof (prfB_guard_ok (qT S) ('K1 (qT c))) as G.
    replace (pgFB (qT S) ('K1 (qT c))) with 'K in G; [exact G|].
    cbn [pgFB]. rewrite dqT_qT, Hc. destruct (chkB_sound_n (csz c) c (le_n _)) as [K _].
    destruct (K S Hc) as [A [B [N [-> _]]]]. cbn [optS]. rewrite dqT_qT.
    destruct (combination_eq_dec _ _) as [|n]; [reflexivity|contradiction].
Qed.

Theorem symB_decl_sound : decl_sound O symB_nm D_symB.
Proof using HO HA.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec symcB C)) as E.
  destruct (combination_eq_dec symcB C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O) in Hc; [subst c|exact symcB_concrete].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (sym_elimB_ok _ _ U)) as EU.
  unfold symEB in EU. destruct (combination_eq_dec U _) as [HU|]; [|discriminate].
  injection EU as ->. set (r := R3c U) in *. rewrite HU in Hv.
  destruct (proofB_inv v r Hv) as [x [X [A [B [N [-> [Hx [Ec Er]]]]]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (symcB_eval x r)) as ->.
  set (X' := Fk (Fk (Sm Lf) X) Lf).
  assert (Hg2 : pgFB (swn r) ('K1 X') = 'K).
  { unfold X', pgFB. cbn [dqT]. cbn [chkB]. rewrite Ec. cbn [optS].
    unfold swn. rewrite dqT_qT, Er. cbn [swS L R].
    destruct (combination_eq_dec _ _) as [|n]; [reflexivity|contradiction]. }
  apply (infer_tag O _ _ ('K1 X') (D_prfB (swn r))); [ |apply HA|].
  - apply infer_fork with (U1 := Lf) (U2 := X'); [reflexivity|apply infer_leaf| |reflexivity].
    apply infer_fork with (U1 := Fk (Sm Lf) X) (U2 := Lf); [reflexivity| |apply infer_leaf|reflexivity].
    apply infer_fork with (U1 := Sm Lf) (U2 := X); [reflexivity|apply infer_stem, infer_leaf|exact Hx|reflexivity].
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    pose proof (prfB_guard_ok (swn r) ('K1 X')) as G. rewrite Hg2 in G. exact G.
Qed.

Theorem trB_decl_sound : decl_sound O trB_nm D_trB.
Proof using HO HA.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec trcB C)) as E.
  destruct (combination_eq_dec trcB C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O) in Hc; [subst c|exact trcB_concrete].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (tr_elimB_ok _ _ U)) as EU.
  unfold trEB in EU. set (r1 := R3c (PU1 U)) in *. set (r2 := R3c (PU2 U)) in *.
  destruct (combination_eq_dec U _) as [HU|]; [|discriminate].
  destruct (trnS r1 r2) as [nm|] eqn:Et; [|discriminate]. injection EU as ->.
  rewrite HU in Hv. destruct (pair_type_inv O v _ _ Hv) as [v1 [v2 [-> [Hv1 Hv2]]]].
  destruct (proofB_inv v1 r1 Hv1) as [x1 [X1 [A [B [N [-> [Hx1 [Ec1 Er1]]]]]]]].
  destruct (proofB_inv v2 r2 Hv2) as [x2 [X2 [B2 [D [N2 [-> [Hx2 [Ec2 Er2]]]]]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (trcB_eval x1 r1 x2 r2 nm Et)) as ->.
  unfold trnS in Et. rewrite Er1, Er2 in Et. cbn [L R] in Et.
  destruct (combination_eq_dec (Fk B N) (Fk B2 N2)) as [EB|]; [|discriminate].
  injection Et as <-. injection EB as <- <-.
  destruct (accepted_forkB X1 _ Ec1) as [a1 [b1 [c1 ->]]].
  destruct (fork_value O x1 a1 b1 c1 Hx1) as [y1 [z1 [-> _]]].
  set (X' := Fk (Fk (tg 3) (Fk (Fk (Fk (Fk a1 b1) c1) X2) Lf)) Lf).
  assert (Hg2 : pgFB (qT (Fk (Fk A D) N)) ('K1 X') = 'K).
  { cbn [pgFB].
    replace (dqT X') with (Fk (tg 3) (Fk (dqT (Fk (Fk a1 b1) c1)) (dqT X2))) by reflexivity.
    rewrite (chkB_trans3 _ _ _ _ _ _ Ec1 Ec2). cbn [optS]. rewrite dqT_qT.
    destruct (combination_eq_dec _ _) as [|n]; [reflexivity|contradiction]. }
  apply (infer_tag O _ _ ('K1 X') (D_prfB (qT (Fk (Fk A D) N)))); [ |apply HA|].
  - unfold Xtr, X'.
    apply infer_fork with (U1 := Lf) (U2 := Fk (Fk (tg 3) (Fk (Fk (Fk (Fk a1 b1) c1) X2) Lf)) Lf); [reflexivity|apply infer_leaf| |reflexivity].
    apply infer_fork with (U1 := Fk (tg 3) (Fk (Fk (Fk (Fk a1 b1) c1) X2) Lf)) (U2 := Lf); [reflexivity| |apply infer_leaf|reflexivity].
    apply infer_fork with (U1 := tg 3) (U2 := Fk (Fk (Fk (Fk a1 b1) c1) X2) Lf); [reflexivity| | |reflexivity].
    + apply concrete_is_self_typed; reflexivity.
    + apply infer_fork with (U1 := Fk (Fk (Fk a1 b1) c1) X2) (U2 := Lf); [reflexivity| |apply infer_leaf|reflexivity].
      apply infer_fork with (U1 := Fk (Fk a1 b1) c1) (U2 := X2); [reflexivity|exact Hx1|exact Hx2|reflexivity].
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    pose proof (prfB_guard_ok (qT (Fk (Fk A D) N)) ('K1 X')) as G. rewrite Hg2 in G. exact G.
Qed.
End PB.

(** ** What the eliminators return at proof types (used for the type theorems in r89) *)
Lemma symEB_at : forall A B N, symEB (ProofB (Fk (Fk A B) N)) = Sm (ProofB (Fk (Fk B A) N)).
Proof.
  intros A B N. unfold symEB, R3c, ProofB, pB_name. cbn [R].
  destruct (combination_eq_dec _ _) as [_|n]; [|contradiction].
  unfold swn. rewrite dqT_qT. reflexivity.
Qed.

Lemma trEB_at : forall A B D N,
  trEB (ProofB (Fk (Fk A B) N) '* ProofB (Fk (Fk B D) N)) = Sm (ProofB (Fk (Fk A D) N)).
Proof.
  intros A B D N. unfold trEB, PU1, PU2, R3c, ProofB, pB_name. cbn [L R].
  destruct (combination_eq_dec _ _) as [_|n]; [|contradiction].
  unfold trnS. rewrite !dqT_qT. cbn [L R].
  destruct (combination_eq_dec _ _) as [_|n]; [reflexivity|contradiction].
Qed.

Definition r87_results := (pB_decl_sound, typed_proofB_holds_O, prfB_typed_O, symB_decl_sound, trB_decl_sound,
  symEB_at, trEB_at).
