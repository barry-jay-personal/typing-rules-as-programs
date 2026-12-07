(** * r111 (2026-12-04): proof_ontology4, stage C: the family Pf4 and template generators.
      Pf4 J = label[Fk pf4_nm (qT J)],  pf4_nm = Sm^106 Lf.
    A carrier K1 X is admitted when chkSF4 (r110), run on dqT X, returns a fork
    equal to the unquoted judgement.
    A generator is given by a certificate TEMPLATE tm: an extraction
    expression (r110's extT4) which, from the list L of argument judgements,
    builds a certificate whose sub-certificates may be holes (hole i).
    - The eliminator computes the result judgement R = chkH L (extT4 tm L):
      the checker itself, with the holes proving the argument judgements.
    - The carrier computes the same R, and fills the holes of extT4 tm L with
      the quoted argument certificates (subQ).
    - chk_subQ: the checker on the filled template returns exactly R,
      whenever each argument certificate proves its argument judgement.
    So every template is sound: decl-soundness is proved once, for all
    templates, with no side condition.  The carrier is a fixed program gT1 /
    gT2 composed with the quoted template, so its concreteness is also proved
    once.  Arities: one and two holes (unary and binary generators). *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans department.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require Import r1 r92 r97 r98 r99 r101 r103 r104 r108 r109 r110.
Open Scope string_scope.

Local Notation Lo := BigStep.functions.left_of.
Local Notation Ro := BigStep.functions.right_of.
Local Notation St := BigStep.updates.stem_of.
Local Notation get_s := BigStep.updates.get_s.

Local Ltac detx := repeat match goal with
  H1 : ?e ==> ?x, H2 : ?e ==> ?y |- _ =>
    tryif constr_eq x y then fail else
    (pose proof (eval_deterministic _ _ H1 _ H2) as ?E; clear H2;
     first [discriminate E | injection E as ?E; subst | subst])
  end.
Local Ltac sp2 H := destruct (appl_inv _ _ _ _ H) as (? & ? & ?); clear H.
Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].

(** ** The family *)
Definition pf4_nm : Combination := Nat.iter 106 Sm Lf.
Definition pf4_name (J : Combination) : Combination := Fk pf4_nm (qT J).
Definition Pf4 (J : Combination) : Combination := 'label[pf4_name J].

Definition pfg4_prog : Combination := Eval cbv -[chkSF4 dqP equal] in to_tree (star "r" (star "F"
  (case3 (Ref "F") (Val 'KI) "u" (Val 'KI) "a" "X"
     (case3 (Ref "a")
        (case3 (Val chkSF4 @@ (Val dqP @@ Ref "X")) (Val 'KI) "u" (Val 'KI) "x" "y"
           (Val equal @@ fk (Ref "x") (Ref "y") @@ (Val dqP @@ Ref "r")))
        "u" (Val 'KI) "x" "y" (Val 'KI))))).
Definition pf4_guard (r : Combination) : Combination := 'wait[pfg4_prog, r].
Definition D_Pf4 (r : Combination) : Combination := pf4_guard r '* thm_elim.

Definition pf4_entry : Combination := Eval cbv -[get_par pf4_nm pfg4_prog thm_elim] in to_tree
  (star "n" (star "a"
    (''onStem1 (star "r" (Val Lf @@ (''wait[Val pfg4_prog, Ref "r"] ''* Val thm_elim)))
       @@ (Val (get_par pf4_nm) @@ Ref "n")))).

Local Opaque equal chkSF4 chkHF dqP qP get_par get_l get_r get_s extQ4_1 subQF.

Lemma pf4_guard_hit : forall r X, isFk (dqT r) = true -> chkS4 (dqT X) = dqT r -> pf4_guard r @ ('K1 X) ==> 'K.
Proof.
  intros r X Hf Hc. unfold pf4_guard. apply wait_eval.
  pose proof (dqP_ok r) as K1. pose proof (dqP_ok X) as K2.
  pose proof (chkSF4_ok (dqT X)) as K3. rewrite Hc in K3.
  destruct (dqT r) as [| |x y] eqn:Er; try discriminate.
  pose proof (equal_eq (Fk x y)) as K4. apply app2_inv in K4 as [e4 [K4 K5]].
  unfold pfg4_prog; run.
Qed.

Local Ltac refute_guard H := unfold pfg4_prog in H; repeat (crunch; detx).

Lemma pf4_guard_inv : forall r F, pf4_guard r @ F ==> 'K ->
  exists X, F = 'K1 X /\ isFk (dqT r) = true /\ chkS4 (dqT X) = dqT r.
Proof.
  intros r F H. unfold pf4_guard in H. apply wait_eval_inv in H.
  pose proof (dqP_ok r) as K1.
  destruct F as [|u|[|a1|a1 a2] X]; [refute_guard H|refute_guard H| |refute_guard H|refute_guard H].
  pose proof (dqP_ok X) as K2. pose proof (chkSF4_ok (dqT X)) as K3.
  destruct (chkS4 (dqT X)) as [|u|x y] eqn:EC; [refute_guard H|refute_guard H|].
  unfold pfg4_prog in H. repeat (crunch; detx).
  match goal with He : equal @ ?a ==> ?e, He2 : ?e @ ?b ==> 'K |- _ =>
    assert (Heq : equal @ a @r b ==> 'K) by (eapply eval_appl; eassumption);
    destruct (combination_eq_dec a b) as [Eab|Hne];
    [|pose proof (eval_deterministic _ _ Heq _ (equal_neq _ _ Hne)) as Ek; discriminate Ek] end.
  exists X. rewrite <- Eab. auto.
Qed.

Lemma pf4_decl_sound : forall O r, decl_sound O (Fk pf4_nm r) (D_Pf4 r).
Proof.
  intros O r. apply decl_sound_by_typing_values. intros C U V _ HE.
  destruct (appl_inv _ _ _ _ HE) as [p [Hp Hq]].
  destruct (appl_inv _ _ _ _ Hp) as [p2 [Hp2 Hq2]].
  destruct (BigStep.typing.app2_inv _ _ _ _ Hp2) as [p3 [Hp3 Hq3]].
  pose proof (eval_deterministic _ _ Hp3 _ (elim_of_pair _ _)) as ->.
  assert (E1 : thm_elim @ Fk pf4_nm r ==> 'K1 ('K1 Lf)) by (unfold thm_elim; evaluate).
  pose proof (eval_deterministic _ _ Hq3 _ E1) as ->.
  assert (E2 : ('K1 ('K1 Lf)) @ tp O ==> 'K1 Lf) by evaluate.
  pose proof (eval_deterministic _ _ Hq2 _ E2) as ->.
  assert (E3 : ('K1 Lf) @ U ==> Lf) by evaluate.
  pose proof (eval_deterministic _ _ Hq _ E3). discriminate.
Qed.

Lemma pf4_entry_inv : forall n a D, pf4_entry @ n @r a ==> Sm D -> exists r, n = Fk pf4_nm r /\ D = D_Pf4 r.
Proof.
  intros n a D H; unfold pf4_entry in H.
  pose proof (get_par_spec pf4_nm n) as Hp.
  destruct (par_of pf4_nm n) as [r|] eqn:Ep; cbn [opt] in Hp; crunch.
  eexists; split; [apply par_of_some; eassumption|reflexivity].
Qed.
Lemma pf4_entry_hit : forall r a, pf4_entry @ Fk pf4_nm r @r a ==> Sm (D_Pf4 r).
Proof.
  intros r a; unfold pf4_entry.
  pose proof (get_par_spec pf4_nm (Fk pf4_nm r)) as Hp; cbn [par_of] in Hp.
  destruct (combination_eq_dec pf4_nm pf4_nm); [|contradiction]; cbn [opt] in Hp.
  split2; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.
Lemma pf4_entry_miss : forall n a, par_of pf4_nm n = None -> pf4_entry @ n @r a ==> Lf.
Proof.
  intros n a H; unfold pf4_entry.
  pose proof (get_par_spec pf4_nm n) as Hp; rewrite H in Hp; cbn [opt] in Hp.
  split2; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Lemma pf4_name_concrete : forall J, concreteb (pf4_name J) = true.
Proof. intros J. unfold pf4_name. cbn [concreteb label_pair negb andb pf4_nm Nat.iter]. apply qT_concrete. Qed.

Lemma chkS4_fork_cert : forall X, isFk (chkS4 (dqT X)) = true -> exists a b c, X = Fk (Fk a b) c.
Proof.
  intros X H. destruct X as [|u|[|u|a b] c]; try (cbn [dqT chkS4 chkH chkHt isFk nthP] in H; discriminate). eauto.
Qed.

(** ** Filling holes: the checker on the filled template *)
Theorem chk_subQ : forall Xs L, (forall i, chkS4 (dqT (nthP i Xs)) = nthP i L) ->
  forall c, chkS4 (dqT (subQ Xs c)) = chkH L c.
Proof.
  intros Xs L K. fix IH 1. intros c.
  destruct c as [|u|h d]; [reflexivity|cbn [subQ]; rewrite dqT_qT; reflexivity|].
  destruct h as [|t|hx hy]; [exact (K d)| |cbn [subQ]; rewrite dqT_qT; reflexivity].
  destruct d as [|u|P cs]; [cbn [subQ]; rewrite dqT_qT; reflexivity|cbn [subQ]; rewrite dqT_qT; reflexivity|].
  destruct cs as [|u|c1 c2]; [cbn [subQ]; rewrite dqT_qT; reflexivity|cbn [subQ]; rewrite dqT_qT; reflexivity|].
  cbn [subQ dqT]. rewrite !dqT_qT. unfold chkS4. rewrite !chkH_rule.
  change (chkH Lf (dqT (subQ Xs c1))) with (chkS4 (dqT (subQ Xs c1))).
  change (chkH Lf (dqT (subQ Xs c2))) with (chkS4 (dqT (subQ Xs c2))).
  rewrite (IH c1), (IH c2). reflexivity.
Qed.

Lemma nthP_two : forall i a b, nthP i (Fk a (Fk b Lf)) = a \/ nthP i (Fk a (Fk b Lf)) = b \/ nthP i (Fk a (Fk b Lf)) = Lf.
Proof.
  intros [|[|j|]|] a b; cbn [nthP Lo Ro]; auto. right; right. apply nthP_Lf.
Qed.
Lemma nthP_one : forall i a, nthP i (Fk a Lf) = a \/ nthP i (Fk a Lf) = Lf.
Proof. intros [|j|] a; cbn [nthP Lo Ro]; auto. right. apply nthP_Lf. Qed.

(** ** Shapes of quoted and filled trees, for typing *)
Lemma tag_of_notSm : forall a b, (forall f, a <> Sm (Fk Lf f)) -> tag_of (Fk a b) = None.
Proof.
  intros a b H. destruct a as [|a|]; try reflexivity. destruct a as [| |a1 a2]; try reflexivity.
  destruct a1; try reflexivity. exfalso. eapply H. reflexivity.
Qed.
Lemma label_pair_notK : forall u v, (forall f, v <> Fk Lf f) -> label_pair u v = false.
Proof.
  intros u v H. destruct u as [|[|[| |]|]|]; try reflexivity. destruct v as [| |v1 v2]; try reflexivity.
  destruct v1; try reflexivity. exfalso. eapply H. reflexivity.
Qed.
Lemma qT_notK : forall c f, qT c <> Fk Lf f.
Proof. intros [| |] f; cbn [qT]; discriminate. Qed.
Lemma qT_notSm : forall c f, qT c <> Sm (Fk Lf f).
Proof. intros [|[| |]|] f; cbn [qT]; discriminate. Qed.

Lemma subQ_notK : forall Xs, (forall i, nthP i Xs = Lf \/ exists a b c, nthP i Xs = Fk (Fk a b) c) ->
  forall c f, subQ Xs c <> Fk Lf f.
Proof.
  intros Xs HX c f. destruct c as [|u|h d]; [apply qT_notK|apply qT_notK|].
  destruct h as [|t|hx hy]; [|destruct d as [|u|P cs]; [apply qT_notK|apply qT_notK|];
    destruct cs as [|u|c1 c2]; [apply qT_notK|apply qT_notK|cbn [subQ]; discriminate]|apply qT_notK].
  cbn [subQ]. destruct (HX d) as [->|(a & b & c & ->)]; discriminate.
Qed.
Lemma subQ_notSm : forall xs, (forall i, nthP i xs = Lf \/ exists y z, nthP i xs = Fk y z) ->
  forall c f, subQ xs c <> Sm (Fk Lf f).
Proof.
  intros xs HX c f. destruct c as [|u|h d]; [apply qT_notSm|apply qT_notSm|].
  destruct h as [|t|hx hy]; [|destruct d as [|u|P cs]; [apply qT_notSm|apply qT_notSm|];
    destruct cs as [|u|c1 c2]; [apply qT_notSm|apply qT_notSm|cbn [subQ]; discriminate]|apply qT_notSm].
  cbn [subQ]. destruct (HX d) as [->|(y & z & ->)]; discriminate.
Qed.

(** ** The carrier body: argument qT tm '* v *)
Definition qtab4 : Combination := qT tableT4.

Definition gT1 : Combination := Eval cbv -[extQ4_1 chkHF subQF qP dqP get_r pf4_nm qtab4] in
  to_tree (star "a"
   ((star "tm" (star "v"
      ((star "L"
         ((star "c"
            (BigStep.updates.tagger_t (fk (Val pf4_nm)
               (Val qP @@ (Val chkHF @@ fk (Val dqP @@ (Val ('K1 qtab4) @@ Ref "c")) (fk (Ref "L") (Ref "c")))))
              @@ fk (Val Lf) (Val subQF @@ fk (fk (Ref "v" @@ Val Lf) (Val Lf)) (Ref "c"))))
          @@ (Val extQ4_1 @@ fk (Ref "tm") (Ref "L"))))
       @@ fk (Val dqP @@ R4 (Ref "v")) (Val Lf))))
    @@ (Val dqP @@ (Val 'fst @@ Ref "a")) @@ (Val 'snd @@ Ref "a"))).

Definition gT2 : Combination := Eval cbv -[extQ4_1 chkHF subQF qP dqP get_r pf4_nm qtab4] in
  to_tree (star "a"
   ((star "tm" (star "p" (star "q"
      ((star "L"
         ((star "c"
            (BigStep.updates.tagger_t (fk (Val pf4_nm)
               (Val qP @@ (Val chkHF @@ fk (Val dqP @@ (Val ('K1 qtab4) @@ Ref "c")) (fk (Ref "L") (Ref "c")))))
              @@ fk (Val Lf) (Val subQF @@ fk (fk (Ref "p" @@ Val Lf) (fk (Ref "q" @@ Val Lf) (Val Lf))) (Ref "c"))))
          @@ (Val extQ4_1 @@ fk (Ref "tm") (Ref "L"))))
       @@ fk (Val dqP @@ R4 (Ref "p")) (fk (Val dqP @@ R4 (Ref "q")) (Val Lf))))))
    @@ (Val dqP @@ (Val 'fst @@ Ref "a")) @@ (Val 'fst @@ (Val 'snd @@ Ref "a")) @@ (Val 'snd @@ (Val 'snd @@ Ref "a")))).

Lemma gT1_concrete : concreteb gT1 = true. Proof. vm_compute. reflexivity. Qed.
Lemma gT2_concrete : concreteb gT2 = true. Proof. vm_compute. reflexivity. Qed.

Definition L1 (J1 : Combination) : Combination := Fk J1 Lf.
Definition L2 (J1 J2 : Combination) : Combination := Fk J1 (Fk J2 Lf).

Lemma gT1_eval : forall tm x r,
  gT1 @ (qT tm '* 'tagged['K1 x, Fk pf4_nm r])
    ==> 'tagged['K1 (subQ (Fk x Lf) (extT4 tm (L1 (dqT r)))), Fk pf4_nm (qT (chkH (L1 (dqT r)) (extT4 tm (L1 (dqT r)))))].
Proof.
  intros tm x r. set (L := L1 (dqT r)). set (c := extT4 tm L).
  pose proof (fst_pair (qT tm) ('tagged['K1 x, Fk pf4_nm r])) as F1.
  pose proof (snd_pair (qT tm) ('tagged['K1 x, Fk pf4_nm r])) as F2.
  pose proof (dqP_ok (qT tm)) as D0. rewrite dqT_qT in D0.
  destruct (tagged_R4 x pf4_nm r) as (a & b & c' & G1 & G2 & G3 & G4).
  pose proof (dqP_ok r) as D. pose proof (extQ4_1_ok tm L) as E. fold c in E.
  pose proof (dqP_ok qtab4) as T. unfold qtab4 in T. rewrite dqT_qT in T.
  pose proof (chkHF_ok tableT4 L c) as K. change (chkHt tableT4 L c) with (chkH L c) in K.
  pose proof (qP_ok (chkH L c)) as Q. pose proof (subQF_ok (Fk x Lf) c) as S.
  unfold gT1, L, L1 in *. run.
Qed.

Lemma gT2_eval : forall tm x1 r1 x2 r2,
  gT2 @ (qT tm '* ('tagged['K1 x1, Fk pf4_nm r1] '* 'tagged['K1 x2, Fk pf4_nm r2]))
    ==> 'tagged['K1 (subQ (Fk x1 (Fk x2 Lf)) (extT4 tm (L2 (dqT r1) (dqT r2)))),
                 Fk pf4_nm (qT (chkH (L2 (dqT r1) (dqT r2)) (extT4 tm (L2 (dqT r1) (dqT r2)))))].
Proof.
  intros tm x1 r1 x2 r2. set (L := L2 (dqT r1) (dqT r2)). set (c := extT4 tm L).
  set (v := 'tagged['K1 x1, Fk pf4_nm r1] '* 'tagged['K1 x2, Fk pf4_nm r2]).
  pose proof (fst_pair (qT tm) v) as F1. pose proof (snd_pair (qT tm) v) as F2.
  pose proof (fst_pair ('tagged['K1 x1, Fk pf4_nm r1]) ('tagged['K1 x2, Fk pf4_nm r2])) as F3.
  pose proof (snd_pair ('tagged['K1 x1, Fk pf4_nm r1]) ('tagged['K1 x2, Fk pf4_nm r2])) as F4.
  unfold v in *.
  pose proof (dqP_ok (qT tm)) as D0. rewrite dqT_qT in D0.
  destruct (tagged_R4 x1 pf4_nm r1) as (a & b & c1 & G1 & G2 & G3 & G4).
  destruct (tagged_R4 x2 pf4_nm r2) as (a' & b' & c1' & H1 & H2 & H3 & H4).
  pose proof (dqP_ok r1) as D1. pose proof (dqP_ok r2) as D2.
  pose proof (extQ4_1_ok tm L) as E. fold c in E.
  pose proof (dqP_ok qtab4) as T. unfold qtab4 in T. rewrite dqT_qT in T.
  pose proof (chkHF_ok tableT4 L c) as K. change (chkHt tableT4 L c) with (chkH L c) in K.
  pose proof (qP_ok (chkH L c)) as Q. pose proof (subQF_ok (Fk x1 (Fk x2 Lf)) c) as S.
  unfold gT2, L, L2 in *. run.
Qed.

(** The carrier of a template: the fixed body composed with the quoted template. *)
Definition Ct1 (tm : Combination) : Combination := comp gT1 (pr ('K1 (qT tm)) 'I).
Definition Ct2 (tm : Combination) : Combination := comp gT2 (pr ('K1 (qT tm)) 'I).

Lemma concreteb_comp_pr : forall g q, concreteb (comp g (pr ('K1 q) 'I)) = concreteb g && concreteb q.
Proof.
  intros g q. unfold comp, pr. cbn [concreteb label_pair negb andb].
  destruct (concreteb g), (concreteb q); reflexivity.
Qed.
Lemma Ct1_concrete : forall tm, concreteb (Ct1 tm) = true.
Proof. intros tm. unfold Ct1. rewrite concreteb_comp_pr, gT1_concrete, qT_concrete. reflexivity. Qed.
Lemma Ct2_concrete : forall tm, concreteb (Ct2 tm) = true.
Proof. intros tm. unfold Ct2. rewrite concreteb_comp_pr, gT2_concrete, qT_concrete. reflexivity. Qed.

Lemma Ct_eval : forall g tm v w, g @ (qT tm '* v) ==> w -> comp g (pr ('K1 (qT tm)) 'I) @ v ==> w.
Proof.
  intros g tm v w H. apply comp_iff. exists (qT tm '* v). split; [|exact H].
  apply pr_iff. exists (qT tm), v. split; [apply K_iff; reflexivity|split; [apply I_iff; reflexivity|reflexivity]].
Qed.

(** ** The eliminators: the result judgement is the checker's, on the template with holes *)
Definition geT1 (tm : Combination) : Combination :=
  Eval cbv -[equal extQ4_1 chkHF qP dqP get_r get_l pf4_nm tableT4] in
  to_tree (star "n" (star "a" (star "U"
   ((star "r"
      ((star "L"
         ((star "R"
            (Val equal @@ Ref "U" @@ BigStep.updates.lab (fk (Val pf4_nm) (Ref "r"))
              @@ (case3 (Ref "R") (Val Lf) "u" (Val Lf) "x" "y"
                    (sm (BigStep.updates.lab (fk (Val pf4_nm) (Val qP @@ Ref "R")))))
              @@ Val Lf))
          @@ (Val chkHF @@ fk (Val tableT4) (fk (Ref "L") (Val extQ4_1 @@ fk (Val tm) (Ref "L"))))))
       @@ fk (Val dqP @@ Ref "r") (Val Lf)))
    @@ R3 (Ref "U"))))).

Definition gET1 (tm U : Combination) : Combination :=
  let r := R3c U in let L := L1 (dqT r) in let R := chkH L (extT4 tm L) in
  if combination_eq_dec U ('label[Fk pf4_nm r]) then
    match R with Fk _ _ => Sm ('label[Fk pf4_nm (qT R)]) | _ => Lf end
  else Lf.

Lemma geT1_ok : forall tm m a U, geT1 tm @ m @r a @r U ==> gET1 tm U.
Proof.
  intros tm m a U. unfold gET1, R3c.
  pose proof (get_r_spec U) as G1. pose proof (get_r_spec (Ro U)) as G2. pose proof (get_r_spec (Ro (Ro U))) as G3.
  set (r := Ro (Ro (Ro U))) in *.
  pose proof (dqP_ok r) as D.
  set (L := L1 (dqT r)).
  pose proof (extQ4_1_ok tm L) as E.
  pose proof (chkHF_ok tableT4 L (extT4 tm L)) as K. change (chkHt tableT4 L (extT4 tm L)) with (chkH L (extT4 tm L)) in K.
  pose proof (equal_bt U ('label[Fk pf4_nm r])) as E1. sp2 E1.
  destruct (chkH L (extT4 tm L)) as [|u0|xa ya] eqn:ER.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geT1, L, L1 in *; run.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geT1, L, L1 in *; run.
  - pose proof (qP_ok (Fk xa ya)) as Q.
    destruct (combination_eq_dec U _); cbn [bt] in *; unfold geT1, L, L1 in *; run.
Qed.

Definition geT2 (tm : Combination) : Combination :=
  Eval cbv -[equal extQ4_1 chkHF qP dqP get_r get_l get_s pf4_nm tableT4] in
  to_tree (star "n" (star "a" (star "U"
   ((star "r1" (star "r2"
      ((star "L"
         ((star "R"
            (Val equal @@ Ref "U" @@ (BigStep.updates.lab (fk (Val pf4_nm) (Ref "r1")) ''* BigStep.updates.lab (fk (Val pf4_nm) (Ref "r2")))
              @@ (case3 (Ref "R") (Val Lf) "u" (Val Lf) "x" "y"
                    (sm (BigStep.updates.lab (fk (Val pf4_nm) (Val qP @@ Ref "R")))))
              @@ Val Lf))
          @@ (Val chkHF @@ fk (Val tableT4) (fk (Ref "L") (Val extQ4_1 @@ fk (Val tm) (Ref "L"))))))
       @@ fk (Val dqP @@ Ref "r1") (fk (Val dqP @@ Ref "r2") (Val Lf)))))
    @@ XU1 @@ XU2)))).

Definition gET2 (tm U : Combination) : Combination :=
  let r1 := R3c (PU1 U) in let r2 := R3c (PU2 U) in
  let L := L2 (dqT r1) (dqT r2) in let R := chkH L (extT4 tm L) in
  if combination_eq_dec U ('label[Fk pf4_nm r1] '* 'label[Fk pf4_nm r2]) then
    match R with Fk _ _ => Sm ('label[Fk pf4_nm (qT R)]) | _ => Lf end
  else Lf.

Lemma geT2_ok : forall tm m a U, geT2 tm @ m @r a @r U ==> gET2 tm U.
Proof.
  intros tm m a U. unfold gET2, PU1, PU2, R3c.
  set (P0 := match Lo U with Sm P => P | _ => Lf end).
  pose proof (get_l_spec U) as A1. pose proof (get_s_spec (Lo U)) as A2.
  assert (A2b : get_s @ Lo U ==> P0) by (unfold P0; destruct (Lo U); exact A2). clear A2.
  pose proof (get_r_spec P0) as A3. pose proof (get_r_spec (Ro P0)) as A4.
  pose proof (get_r_spec (Ro (Ro P0))) as A5. pose proof (get_r_spec (Ro (Ro (Ro P0)))) as A6.
  pose proof (get_r_spec (Ro (Ro (Ro (Ro P0))))) as A7.
  pose proof (get_r_spec U) as B3. pose proof (get_r_spec (Ro U)) as B4.
  pose proof (get_r_spec (Ro (Ro U))) as B5. pose proof (get_r_spec (Ro (Ro (Ro U)))) as B6.
  pose proof (get_r_spec (Ro (Ro (Ro (Ro U))))) as B7.
  set (r1 := Ro (Ro (Ro (Ro (Ro P0))))) in *. set (r2 := Ro (Ro (Ro (Ro (Ro U))))) in *.
  pose proof (dqP_ok r1) as D1. pose proof (dqP_ok r2) as D2.
  set (L := L2 (dqT r1) (dqT r2)).
  pose proof (extQ4_1_ok tm L) as E.
  pose proof (chkHF_ok tableT4 L (extT4 tm L)) as K. change (chkHt tableT4 L (extT4 tm L)) with (chkH L (extT4 tm L)) in K.
  pose proof (equal_bt U ('label[Fk pf4_nm r1] '* 'label[Fk pf4_nm r2])) as E1. sp2 E1.
  destruct (chkH L (extT4 tm L)) as [|u0|xa ya] eqn:ER.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geT2, L, L2 in *; run.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geT2, L, L2 in *; run.
  - pose proof (qP_ok (Fk xa ya)) as Q.
    destruct (combination_eq_dec U _); cbn [bt] in *; unfold geT2, L, L2 in *; run.
Qed.

Definition D_T1 (tm : Combination) : Combination := guard1 (Ct1 tm) '* geT1 tm.
Definition D_T2 (tm : Combination) : Combination := guard1 (Ct2 tm) '* geT2 tm.

(** ** At any ontology that declares the family *)
Section PfO4.
Variable O : Combination.
Hypothesis HO : forall r D, O @ Fk pf4_nm r @r tp O ==> Sm D -> D = D_Pf4 r.
Hypothesis HA : forall r, O @ Fk pf4_nm r @r tp O ==> Sm (D_Pf4 r).
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

Lemma pf4_inv_K1 : forall v r, v : 'label[Fk pf4_nm r] ->
  exists x X, v = 'tagged['K1 x, Fk pf4_nm r] /\ x : X /\ isFk (dqT r) = true /\ chkS4 (dqT X) = dqT r.
Proof using HO.
  intros v r H. destruct (no_junk O v _ H) as [c [F [D [-> [Hc [HD HG]]]]]].
  rewrite (HO _ _ HD) in HG.
  destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [g [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  destruct (pf4_guard_inv _ _ HG') as [X [-> [Hf Hr]]].
  destruct (type_Fk_inv O _ _ _ Hc) as [[n E]|[u1 [u2 [-> [_ [Hu1 [Hu2 _]]]]]]]; [discriminate|].
  apply (type_Lf_inv O) in Hu1. subst u1. exists u2, X. auto.
Qed.

(** A value of Pf4[J] carries a certificate that chkS4 accepts for J; J holds and its sorts are valid. *)
Theorem Pf4_holds_O : forall v J, v : Pf4 J ->
  exists x X, v = 'tagged['K1 x, pf4_name J] /\ x : X /\ chkS4 (dqT X) = J /\ holdsJ J /\ validJ J = true.
Proof using HO.
  intros v J H. unfold Pf4, pf4_name in H.
  destruct (pf4_inv_K1 v _ H) as [x [X [-> [Hx [Hf Hc]]]]]. rewrite dqT_qT in Hf, Hc.
  exists x, X. split; [reflexivity|]. split; [exact Hx|]. split; [exact Hc|].
  destruct (chkR4_sound _ _ (chkS4_chkR4 (dqT X))) as [E|K]; rewrite Hc in E || rewrite Hc in K.
  - rewrite E in Hf. discriminate Hf.
  - exact K.
Qed.

Theorem Pf4_intro_O : forall c J, chkS4 c = J -> isFk J = true -> 'tagged['K1 (qT c), pf4_name J] : Pf4 J.
Proof using HA.
  intros c J Hc Hf.
  apply (infer_tag O _ (pf4_name J) ('K1 (qT c)) (D_Pf4 (qT J))).
  - apply concrete_is_self_typed. cbn [concreteb label_pair negb andb]. apply qT_concrete.
  - apply HA.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    apply pf4_guard_hit; rewrite !dqT_qT; [exact Hf|exact Hc].
Qed.

(** The filled template has the filled type. *)
Lemma subQ_typed : forall xs Xs, (forall i, nthP i xs : nthP i Xs) ->
  (forall i, nthP i Xs = Lf \/ exists a b c, nthP i Xs = Fk (Fk a b) c) ->
  forall c, subQ xs c : subQ Xs c.
Proof.
  intros xs Xs Hx HX.
  assert (Hv : forall i, nthP i xs = Lf \/ exists y z, nthP i xs = Fk y z).
  { intros i. destruct (HX i) as [E|(a & b & c & E)]; pose proof (Hx i) as H; rewrite E in H.
    - left. exact (type_Lf_inv O _ H).
    - right. destruct (fork_value O _ a b c H) as [y [z [E' _]]]. eauto. }
  assert (Q : forall c, qT c : qT c) by (intros c; apply concrete_is_self_typed, qT_concrete).
  fix IH 1. intros c.
  destruct c as [|u|h d]; [exact (Q Lf)|exact (Q (Sm u))|].
  destruct h as [|t|hx hy]; [exact (Hx d)| |exact (Q (Fk (Fk hx hy) d))].
  destruct d as [|u|P cs]; [exact (Q (Fk (Sm t) Lf))|exact (Q (Fk (Sm t) (Sm u)))|].
  destruct cs as [|u|c1 c2]; [exact (Q (Fk (Sm t) (Fk P Lf)))|exact (Q (Fk (Sm t) (Fk P (Sm u))))|].
  cbn [subQ].
  apply infer_fork; [reflexivity| |apply infer_leaf|reflexivity].
  apply infer_fork; [apply tag_of_FkFk|exact (Q (Sm t))| |apply label_pair_FkFk].
  apply infer_fork; [reflexivity| |apply infer_leaf|reflexivity].
  apply infer_fork; [apply tag_of_FkFk|exact (Q P)| |apply label_pair_FkFk].
  apply infer_fork; [reflexivity| |apply infer_leaf|reflexivity].
  apply infer_fork; [apply tag_of_notSm, (subQ_notSm xs Hv)|apply IH|apply IH|].
  apply label_pair_notK, (subQ_notK Xs HX).
Qed.

Lemma K1_subQ_typed : forall xs Xs c, (forall i, nthP i xs : nthP i Xs) ->
  (forall i, nthP i Xs = Lf \/ exists a b c, nthP i Xs = Fk (Fk a b) c) ->
  'K1 (subQ xs c) : 'K1 (subQ Xs c).
Proof.
  intros xs Xs c Hx HX. apply infer_fork; [reflexivity|apply infer_leaf|apply subQ_typed; assumption|reflexivity].
Qed.

(** The result of a template generator is a value of the judgement its eliminator computed. *)
Lemma tmpl_result : forall xs Xs L R c, (forall i, nthP i xs : nthP i Xs) ->
  (forall i, nthP i Xs = Lf \/ exists a b c, nthP i Xs = Fk (Fk a b) c) ->
  (forall i, chkS4 (dqT (nthP i Xs)) = nthP i L) -> chkH L c = R -> isFk R = true ->
  'tagged['K1 (subQ xs c), Fk pf4_nm (qT R)] : Pf4 R.
Proof using HA.
  intros xs Xs L R c Hx HX HL HR Hf.
  apply (infer_tag O _ _ ('K1 (subQ Xs c)) (D_Pf4 (qT R))); [ |apply HA|].
  - apply K1_subQ_typed; assumption.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    apply pf4_guard_hit; rewrite dqT_qT; [exact Hf|]. rewrite (chk_subQ Xs L HL c). exact HR.
Qed.

Theorem gT1_decl_sound : forall tm nm, decl_sound O nm (D_T1 tm).
Proof using HO HA.
  intros tm nm k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec (Ct1 tm) C)) as E.
  destruct (combination_eq_dec (Ct1 tm) C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O) in Hc; [subst c|apply Ct1_concrete].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (geT1_ok _ _ _ U)) as EU.
  unfold gET1 in EU. cbv zeta in EU. set (r := R3c U) in *.
  destruct (combination_eq_dec U _) as [HU|]; [|discriminate].
  destruct (chkH (L1 (dqT r)) (extT4 tm (L1 (dqT r)))) as [|u|x0 y0] eqn:ER; [discriminate|discriminate|].
  injection EU as EV. subst V. rewrite HU in Hv.
  destruct (pf4_inv_K1 v r Hv) as [x [X [-> [Hx [Hf Hr]]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (Ct_eval _ _ _ _ (gT1_eval tm x r))) as ->.
  rewrite ER.
  rewrite <- Hr in Hf. destruct (chkS4_fork_cert X Hf) as [a [b [c ->]]].
  apply (tmpl_result (Fk x Lf) (Fk (Fk (Fk a b) c) Lf) (L1 (dqT r))); [| | |exact ER|reflexivity].
  - intros i. destruct i as [|j|]; cbn [nthP Lo Ro]; [exact Hx|rewrite !nthP_Lf; apply infer_leaf|apply infer_leaf].
  - intros i. destruct (nthP_one i (Fk (Fk a b) c)) as [->| ->]; [right; eauto|left; reflexivity].
  - intros i. destruct i as [|j|]; cbn [nthP Lo Ro]; [exact Hr|rewrite !nthP_Lf; reflexivity|reflexivity].
Qed.

Theorem gT2_decl_sound : forall tm nm, decl_sound O nm (D_T2 tm).
Proof using HO HA.
  intros tm nm k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec (Ct2 tm) C)) as E.
  destruct (combination_eq_dec (Ct2 tm) C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O) in Hc; [subst c|apply Ct2_concrete].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (geT2_ok _ _ _ U)) as EU.
  unfold gET2 in EU. cbv zeta in EU. set (r1 := R3c (PU1 U)) in *. set (r2 := R3c (PU2 U)) in *.
  destruct (combination_eq_dec U _) as [HU|]; [|discriminate].
  destruct (chkH (L2 (dqT r1) (dqT r2)) (extT4 tm (L2 (dqT r1) (dqT r2)))) as [|u|x0 y0] eqn:ER; [discriminate|discriminate|].
  injection EU as EV. subst V. rewrite HU in Hv.
  destruct (pair_type_inv O v _ _ Hv) as [v1 [v2 [-> [Hv1 Hv2]]]].
  destruct (pf4_inv_K1 v1 r1 Hv1) as [x1 [X1 [-> [Hx1 [Hf1 Hr1]]]]].
  destruct (pf4_inv_K1 v2 r2 Hv2) as [x2 [X2 [-> [Hx2 [Hf2 Hr2]]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (Ct_eval _ _ _ _ (gT2_eval tm x1 r1 x2 r2))) as ->.
  rewrite ER.
  rewrite <- Hr1 in Hf1. destruct (chkS4_fork_cert X1 Hf1) as [a1 [b1 [c1 ->]]].
  rewrite <- Hr2 in Hf2. destruct (chkS4_fork_cert X2 Hf2) as [a2 [b2 [c2 ->]]].
  apply (tmpl_result (Fk x1 (Fk x2 Lf)) (Fk (Fk (Fk a1 b1) c1) (Fk (Fk (Fk a2 b2) c2) Lf)) (L2 (dqT r1) (dqT r2))); [| | |exact ER|reflexivity].
  - intros i. destruct i as [|[|j|]|]; cbn [nthP Lo Ro]; [exact Hx1|exact Hx2|rewrite !nthP_Lf; apply infer_leaf
      |apply infer_leaf|apply infer_leaf].
  - intros i. destruct (nthP_two i (Fk (Fk a1 b1) c1) (Fk (Fk a2 b2) c2)) as [->|[->| ->]]; [right; eauto|right; eauto|left; reflexivity].
  - intros i. destruct i as [|[|j|]|]; cbn [nthP Lo Ro]; [exact Hr1|exact Hr2|rewrite !nthP_Lf; reflexivity|reflexivity|reflexivity].
Qed.
End PfO4.

(** ** Type theorems, at any ontology with the generator's row *)
Lemma gET1_at : forall tm J1, gET1 tm (Pf4 J1) =
  match chkH (L1 J1) (extT4 tm (L1 J1)) with Fk a b => Sm (Pf4 (Fk a b)) | _ => Lf end.
Proof.
  intros tm J1. unfold gET1, R3c, Pf4, pf4_name. cbn [Ro]. rewrite dqT_qT.
  destruct (combination_eq_dec _ _) as [_|n0]; [|contradiction n0; reflexivity].
  destruct (chkH _ _); reflexivity.
Qed.
Lemma gET2_at : forall tm J1 J2, gET2 tm (Pf4 J1 '* Pf4 J2) =
  match chkH (L2 J1 J2) (extT4 tm (L2 J1 J2)) with Fk a b => Sm (Pf4 (Fk a b)) | _ => Lf end.
Proof.
  intros tm J1 J2. unfold gET2, PU1, PU2, R3c, Pf4, pf4_name. cbn [Lo Ro]. rewrite !dqT_qT.
  destruct (combination_eq_dec _ _) as [_|n0]; [|contradiction n0; reflexivity].
  destruct (chkH _ _); reflexivity.
Qed.

Section GenTypes4.
Variable O : Combination.

Theorem gT1_type : forall tm nm J1 J, O @ nm @r tp O ==> Sm (D_T1 tm) ->
  chkH (L1 J1) (extT4 tm (L1 J1)) = J -> isFk J = true -> tp O @ 'label[nm] @r Pf4 J1 ==> Sm (Pf4 J).
Proof.
  intros tm nm J1 J Hrow HR Hf. eapply tp_abs; [exact Hrow|]. apply elim_of_fwd.
  pose proof (geT1_ok tm nm (tp O) (Pf4 J1)) as E. rewrite gET1_at, HR in E.
  destruct J; [discriminate|discriminate|exact E].
Qed.
Theorem gT1_refuses : forall tm nm J1, O @ nm @r tp O ==> Sm (D_T1 tm) ->
  isFk (chkH (L1 J1) (extT4 tm (L1 J1))) = false -> tp O @ 'label[nm] @r Pf4 J1 ==> Lf.
Proof.
  intros tm nm J1 Hrow Hf. eapply tp_abs; [exact Hrow|]. apply elim_of_fwd.
  pose proof (geT1_ok tm nm (tp O) (Pf4 J1)) as E. rewrite gET1_at in E.
  destruct (chkH _ _); [exact E|exact E|discriminate].
Qed.
Theorem gT2_type : forall tm nm J1 J2 J, O @ nm @r tp O ==> Sm (D_T2 tm) ->
  chkH (L2 J1 J2) (extT4 tm (L2 J1 J2)) = J -> isFk J = true ->
  tp O @ 'label[nm] @r (Pf4 J1 '* Pf4 J2) ==> Sm (Pf4 J).
Proof.
  intros tm nm J1 J2 J Hrow HR Hf. eapply tp_abs; [exact Hrow|]. apply elim_of_fwd.
  pose proof (geT2_ok tm nm (tp O) (Pf4 J1 '* Pf4 J2)) as E. rewrite gET2_at, HR in E.
  destruct J; [discriminate|discriminate|exact E].
Qed.
Theorem gT2_refuses : forall tm nm J1 J2, O @ nm @r tp O ==> Sm (D_T2 tm) ->
  isFk (chkH (L2 J1 J2) (extT4 tm (L2 J1 J2))) = false -> tp O @ 'label[nm] @r (Pf4 J1 '* Pf4 J2) ==> Lf.
Proof.
  intros tm nm J1 J2 Hrow Hf. eapply tp_abs; [exact Hrow|]. apply elim_of_fwd.
  pose proof (geT2_ok tm nm (tp O) (Pf4 J1 '* Pf4 J2)) as E. rewrite gET2_at in E.
  destruct (chkH _ _); [exact E|exact E|discriminate].
Qed.
End GenTypes4.

(** ** Templates *)
Definition eC (c : Combination) : Combination := Fk (tg 1) c.
Definition eSM (a : Combination) : Combination := Fk (tg 3) a.
Definition eH (i : nat) : Combination := eC (hole i).
Definition eNo : Combination := eC Lf.
Definition trl (n : nat) (es : list Combination) (a b : Combination) : Combination :=
  eFK (eC (Sm (tg n))) (eFK (etup es) (eFK a b)).
(** single rules, the parameters extracted as in r104 *)
Definition tm1 (n : nat) (ext : Combination) : Combination := eFK (eC (Sm (tg n))) (eFK ext (eFK (eH 0) eNo)).
Definition tm2 (n : nat) (ext : Combination) : Combination := eFK (eC (Sm (tg n))) (eFK ext (eFK (eH 0) (eH 1))).
Definition tm_sym := tm1 1 ext_sym.
Definition tm_tr := tm2 2 ext_tr.
Definition tm_pre := tm2 5 ext_pre.
Definition tm_indN := tm2 20 ext_ind.
Definition tm_bc := tm2 21 ext_bc.
(** expressions *)
Definition eS2 (u v : Combination) := eFK (eSM u) v.
Definition eK (c : Combination) := eFK (eC Lf) c.
Definition ecomp (f g : Combination) := eS2 (eK f) g.
Definition epr (f g : Combination) := eS2 (eS2 (eK (eC 'pair)) f) g.
Definition eT := eC T.
Definition eKP := eC KP.
Definition eimpP (p q : Combination) := ecomp (eC impB) (epr p q).
Definition eandP (p q : Combination) := ecomp (eC andB) (epr p q).
(** certificate builders over expressions, as r108's *)
Definition tsym s f g c := trl 1 [s; f; g] c eNo.
Definition ttrans s f g h c1 c2 := trl 2 [s; f; g; h] c1 c2.
Definition tcongSL s f g u c := trl 3 [s; f; g; u] c eNo.
Definition tcongSR s u f g c := trl 4 [s; u; f; g] c eNo.
Definition tlaw1 s a := trl 7 [s; a] eNo eNo.
Definition tbcTpr s G H M := trl 19 [s; G; H; M] eNo eNo.
Definition tprL s p q c1 := tcongSL s (eS2 eKP p) (eS2 eKP eT) q (tcongSR s eKP p eT c1).
Definition tmp (s p q c1 c2 : Combination) : Combination :=
  let m3 := tcongSR s (eK (eC impB)) (epr p q) (epr eT q) (tprL s p q c1) in
  let m4 := ttrans s (eimpP eT q) (eimpP p q) eT (tsym s (eimpP p q) (eimpP eT q) m3) c2 in
  let m6 := ttrans s (eimpP eT q) (ecomp (eC 'I) q) q (tbcTpr s (eC 'I) (eK (eC tt)) q) (tlaw1 s q) in
  ttrans s q (eimpP eT q) eT (tsym s (eimpP eT q) q m6) m4.
Definition tandI (s p q c1 c2 : Combination) : Combination :=
  let m2 := ttrans s (epr p q) (epr eT q) (epr eT eT) (tprL s p q c1) (tcongSR s (eS2 eKP eT) q eT c2) in
  let m3 := tcongSR s (eK (eC andB)) (epr p q) (epr eT eT) m2 in
  let m5 := ttrans s (eandP eT eT) (ecomp (eC 'I) eT) eT (tbcTpr s (eC 'I) (eK (eC ff)) eT) (tlaw1 s eT) in
  ttrans s (eandP p q) (eandP eT eT) eT m3 m5.
(** s and p from the first judgement ThmJ s p; q from the second: ThmJ s q (andI), ThmJ s (impP p q) (mp) *)
Definition tm_andI : Combination := tandI (ej1 eA) (ej2 eA) (ej2 eB) (eH 0) (eH 1).
Definition tm_mp : Combination := tmp (ej1 eA) (ej2 eA) (eRO (eRO (ej2 eB))) (eH 0) (eH 1).

Lemma tm_mp_ext : forall s p s' p' q,
  extT4 tm_mp (L2 (ThmJ s p) (ThmJ s' (impP p' q))) = mp_cert4 s p q (hole 0) (hole 1).
Proof. reflexivity. Qed.
Lemma tm_andI_ext : forall s p s' q,
  extT4 tm_andI (L2 (ThmJ s p) (ThmJ s' q)) = andI_cert4 s p q (hole 0) (hole 1).
Proof. reflexivity. Qed.

(** ** What each template computes *)
Lemma ruleN4_sym : forall s f g, ruleN4 1 (tup [s; f; g]) = RJ (EqJ s f g) Lf (EqJ s g f). Proof. reflexivity. Qed.
Lemma ruleN4_trans : forall s f g h, ruleN4 2 (tup [s; f; g; h]) = RJ (EqJ s f g) (EqJ s g h) (EqJ s f h).
Proof. reflexivity. Qed.
Lemma ruleN4_congSR : forall s u f g, ruleN4 4 (tup [s; u; f; g]) = RJ (EqJ s f g) Lf (EqJ s ('S2[u, f]) ('S2[u, g])).
Proof. reflexivity. Qed.
Lemma ruleN4_pre : forall s' M s f g, ruleN4 5 (tup [s'; M; s; f; g]) =
  RJ (EqJ s f g) (TotJ s' M s) (EqJ s' (comp f M) (comp g M)).
Proof. reflexivity. Qed.

Lemma T_sym : forall s f g, validS s = true -> chkH (L1 (EqJ s f g)) (extT4 tm_sym (L1 (EqJ s f g))) = EqJ s g f.
Proof.
  intros s f g V. change (extT4 tm_sym (L1 (EqJ s f g))) with (c_sym s f g (hole 0)).
  apply c_sym4_ok; [exact V|reflexivity].
Qed.
Lemma T_tr : forall s f g h, validS s = true ->
  chkH (L2 (EqJ s f g) (EqJ s g h)) (extT4 tm_tr (L2 (EqJ s f g) (EqJ s g h))) = EqJ s f h.
Proof.
  intros s f g h V. change (extT4 tm_tr (L2 (EqJ s f g) (EqJ s g h))) with (c_trans s f g h (hole 0) (hole 1)).
  apply c_trans4_ok; [exact V|reflexivity|reflexivity].
Qed.
Lemma T_pre : forall s f g s' M, validS s' = true ->
  chkH (L2 (EqJ s f g) (TotJ s' M s)) (extT4 tm_pre (L2 (EqJ s f g) (TotJ s' M s))) = EqJ s' (comp f M) (comp g M).
Proof.
  intros s f g s' M V. change (extT4 tm_pre (L2 (EqJ s f g) (TotJ s' M s))) with (rl 5 [s'; M; s; f; g] (hole 0) (hole 1)).
  eapply rl4_ok; [apply ruleN4_pre|exact V|apply premOK_self|apply premOK_self].
Qed.
Lemma T_indN : forall p f b h, validS p = true ->
  let L := L2 (EqJ p (comp f (at0 zero)) b) (EqJ (Fk sN p) (comp f stepNm) (comp h (withI f))) in
  chkH L (extT4 tm_indN L) = EqJ (Fk sN p) f (recN b h).
Proof.
  intros p f b h V L. change (extT4 tm_indN L) with (rl 20 [p; f; b; h] (hole 0) (hole 1)).
  eapply rl4_ok; [reflexivity|exact V|apply premOK_self|apply premOK_self].
Qed.
Lemma T_bc : forall p f G H, validS p = true ->
  let L := L2 (EqJ p (comp f (at0 tt)) G) (EqJ p (comp f (at0 ff)) H) in
  chkH L (extT4 tm_bc L) = EqJ (Fk sB p) f (bcase G H).
Proof.
  intros p f G H V L. change (extT4 tm_bc L) with (rl 21 [p; f; G; H] (hole 0) (hole 1)).
  eapply rl4_ok; [reflexivity|exact V|apply premOK_self|apply premOK_self].
Qed.
Lemma T_andI : forall s p q, validS s = true ->
  chkH (L2 (ThmJ s p) (ThmJ s q)) (extT4 tm_andI (L2 (ThmJ s p) (ThmJ s q))) = ThmJ s (andP p q).
Proof. intros s p q V. rewrite tm_andI_ext. apply andI_cert4_okH; [exact V|reflexivity|reflexivity]. Qed.
Lemma T_mp : forall s p q, validS s = true ->
  chkH (L2 (ThmJ s p) (ThmJ s (impP p q))) (extT4 tm_mp (L2 (ThmJ s p) (ThmJ s (impP p q)))) = ThmJ s q.
Proof. intros s p q V. rewrite tm_mp_ext. apply mp_cert4_okH; [exact V|reflexivity|reflexivity]. Qed.

(** refusals *)
Lemma trans_Lf1 : forall H s f g h c1 c2, chkH H c1 <> EqJ s f g -> chkH H (c_trans s f g h c1 c2) = Lf.
Proof.
  intros H s f g h c1 c2 Hne. apply rl4_Lf1. intros p1 p2 J E. rewrite ruleN4_trans in E. unfold RJ in E.
  injection E as <- <- <-. apply premOK_ne; [discriminate|exact Hne].
Qed.
Lemma trans_Lf2 : forall H s f g h c1 c2, chkH H c2 <> EqJ s g h -> chkH H (c_trans s f g h c1 c2) = Lf.
Proof.
  intros H s f g h c1 c2 Hne. apply rl4_Lf2. intros p1 p2 J E. rewrite ruleN4_trans in E. unfold RJ in E.
  injection E as <- <- <-. apply premOK_ne; [discriminate|exact Hne].
Qed.
Lemma congSR_Lf : forall H s u f g c, chkH H c <> EqJ s f g -> chkH H (c_congSR s u f g c) = Lf.
Proof.
  intros H s u f g c Hne. apply rl4_Lf1. intros p1 p2 J E. rewrite ruleN4_congSR in E. unfold RJ in E.
  injection E as <- <- <-. apply premOK_ne; [discriminate|exact Hne].
Qed.

Lemma T_tr_refused : forall s f g s2 g2 h, EqJ s2 g2 h <> EqJ s g h ->
  chkH (L2 (EqJ s f g) (EqJ s2 g2 h)) (extT4 tm_tr (L2 (EqJ s f g) (EqJ s2 g2 h))) = Lf.
Proof.
  intros s f g s2 g2 h Hne. change (extT4 tm_tr (L2 (EqJ s f g) (EqJ s2 g2 h))) with (c_trans s f g h (hole 0) (hole 1)).
  apply trans_Lf2. exact Hne.
Qed.
Lemma T_pre_refused : forall s f g s' M s2, s2 <> s ->
  chkH (L2 (EqJ s f g) (TotJ s' M s2)) (extT4 tm_pre (L2 (EqJ s f g) (TotJ s' M s2))) = Lf.
Proof.
  intros s f g s' M s2 Hne. change (extT4 tm_pre (L2 (EqJ s f g) (TotJ s' M s2))) with (rl 5 [s'; M; s; f; g] (hole 0) (hole 1)).
  apply rl4_Lf2. intros p1 p2 J E. rewrite ruleN4_pre in E. unfold RJ in E. injection E as <- <- <-.
  apply premOK_ne; [discriminate|]. intro X. apply Hne. unfold TotJ in X. injection X; auto.
Qed.
Lemma T_mp_refused : forall s p s' p' q, (s', p') <> (s, p) ->
  chkH (L2 (ThmJ s p) (ThmJ s' (impP p' q))) (extT4 tm_mp (L2 (ThmJ s p) (ThmJ s' (impP p' q)))) = Lf.
Proof.
  intros s p s' p' q Hne. rewrite tm_mp_ext. unfold mp_cert4. cbv zeta.
  apply trans_Lf2. rewrite trans_Lf2; [discriminate|].
  change (chkH (L2 (ThmJ s p) (ThmJ s' (impP p' q))) (hole 1)) with (ThmJ s' (impP p' q)).
  intro X. apply Hne. unfold ThmJ, EqJ, impP, comp, pr in X. injection X. intros. subst. reflexivity.
Qed.
Lemma T_andI_refused : forall s p s' q, s' <> s ->
  chkH (L2 (ThmJ s p) (ThmJ s' q)) (extT4 tm_andI (L2 (ThmJ s p) (ThmJ s' q))) = Lf.
Proof.
  intros s p s' q Hne. rewrite tm_andI_ext. unfold andI_cert4. cbv zeta.
  apply trans_Lf1. rewrite congSR_Lf; [discriminate|]. rewrite trans_Lf2; [discriminate|].
  rewrite congSR_Lf; [discriminate|].
  change (chkH (L2 (ThmJ s p) (ThmJ s' q)) (hole 1)) with (ThmJ s' q).
  intro X. apply Hne. unfold ThmJ, EqJ in X. injection X. auto.
Qed.

(** ** The generators: names and rows *)
Definition sym4_nm : Combination := Nat.iter 107 Sm Lf.
Definition tr4_nm : Combination := Nat.iter 108 Sm Lf.
Definition pre4_nm : Combination := Nat.iter 109 Sm Lf.
Definition indN4_nm : Combination := Nat.iter 110 Sm Lf.
Definition bc4_nm : Combination := Nat.iter 111 Sm Lf.
Definition andI4_nm : Combination := Nat.iter 112 Sm Lf.
Definition mp4_nm : Combination := Nat.iter 113 Sm Lf.

Definition D_sym4 := D_T1 tm_sym.
Definition D_tr4 := D_T2 tm_tr.
Definition D_pre4 := D_T2 tm_pre.
Definition D_indN4 := D_T2 tm_indN.
Definition D_bc4 := D_T2 tm_bc.
Definition D_andI4 := D_T2 tm_andI.
Definition D_mp4 := D_T2 tm_mp.

Section Generators4.
Variable O : Combination.

Theorem sym4_type : O @ sym4_nm @r tp O ==> Sm D_sym4 -> forall s f g, validS s = true ->
  tp O @ 'label[sym4_nm] @r Pf4 (EqJ s f g) ==> Sm (Pf4 (EqJ s g f)).
Proof. intros Hr s f g V. exact (gT1_type O _ _ _ _ Hr (T_sym s f g V) eq_refl). Qed.
Theorem tr4_type : O @ tr4_nm @r tp O ==> Sm D_tr4 -> forall s f g h, validS s = true ->
  tp O @ 'label[tr4_nm] @r (Pf4 (EqJ s f g) '* Pf4 (EqJ s g h)) ==> Sm (Pf4 (EqJ s f h)).
Proof. intros Hr s f g h V. exact (gT2_type O _ _ _ _ _ Hr (T_tr s f g h V) eq_refl). Qed.
Theorem pre4_type : O @ pre4_nm @r tp O ==> Sm D_pre4 -> forall s f g s' M, validS s' = true ->
  tp O @ 'label[pre4_nm] @r (Pf4 (EqJ s f g) '* Pf4 (TotJ s' M s)) ==> Sm (Pf4 (EqJ s' (comp f M) (comp g M))).
Proof. intros Hr s f g s' M V. exact (gT2_type O _ _ _ _ _ Hr (T_pre s f g s' M V) eq_refl). Qed.
Theorem indN4_type : O @ indN4_nm @r tp O ==> Sm D_indN4 -> forall p f b h, validS p = true ->
  tp O @ 'label[indN4_nm] @r (Pf4 (EqJ p (comp f (at0 zero)) b) '* Pf4 (EqJ (Fk sN p) (comp f stepNm) (comp h (withI f))))
    ==> Sm (Pf4 (EqJ (Fk sN p) f (recN b h))).
Proof. intros Hr p f b h V. exact (gT2_type O _ _ _ _ _ Hr (T_indN p f b h V) eq_refl). Qed.
Theorem bc4_type : O @ bc4_nm @r tp O ==> Sm D_bc4 -> forall p f G H, validS p = true ->
  tp O @ 'label[bc4_nm] @r (Pf4 (EqJ p (comp f (at0 tt)) G) '* Pf4 (EqJ p (comp f (at0 ff)) H))
    ==> Sm (Pf4 (EqJ (Fk sB p) f (bcase G H))).
Proof. intros Hr p f G H V. exact (gT2_type O _ _ _ _ _ Hr (T_bc p f G H V) eq_refl). Qed.
(** andI : Pf[ThmJ s p] * Pf[ThmJ s q] -> Pf[ThmJ s (andP p q)] *)
Theorem andI4_type : O @ andI4_nm @r tp O ==> Sm D_andI4 -> forall s p q, validS s = true ->
  tp O @ 'label[andI4_nm] @r (Pf4 (ThmJ s p) '* Pf4 (ThmJ s q)) ==> Sm (Pf4 (ThmJ s (andP p q))).
Proof. intros Hr s p q V. exact (gT2_type O _ _ _ _ _ Hr (T_andI s p q V) eq_refl). Qed.
(** mp : Pf[ThmJ s p] * Pf[ThmJ s (impP p q)] -> Pf[ThmJ s q] *)
Theorem mp4_type : O @ mp4_nm @r tp O ==> Sm D_mp4 -> forall s p q, validS s = true ->
  tp O @ 'label[mp4_nm] @r (Pf4 (ThmJ s p) '* Pf4 (ThmJ s (impP p q))) ==> Sm (Pf4 (ThmJ s q)).
Proof. intros Hr s p q V. exact (gT2_type O _ _ _ _ _ Hr (T_mp s p q V) eq_refl). Qed.

(** refusals: no type *)
Theorem trans4_mismatch : O @ tr4_nm @r tp O ==> Sm D_tr4 -> forall s f g s2 g2 h,
  EqJ s2 g2 h <> EqJ s g h -> tp O @ 'label[tr4_nm] @r (Pf4 (EqJ s f g) '* Pf4 (EqJ s2 g2 h)) ==> Lf.
Proof. intros Hr s f g s2 g2 h Hne. apply (gT2_refuses O _ _ _ _ Hr). rewrite T_tr_refused by exact Hne. reflexivity. Qed.
Theorem instance4_refusal : O @ pre4_nm @r tp O ==> Sm D_pre4 -> forall s f g s' M s2,
  s2 <> s -> tp O @ 'label[pre4_nm] @r (Pf4 (EqJ s f g) '* Pf4 (TotJ s' M s2)) ==> Lf.
Proof. intros Hr s f g s' M s2 Hne. apply (gT2_refuses O _ _ _ _ Hr). rewrite T_pre_refused by exact Hne. reflexivity. Qed.
Theorem mp4_refusal : O @ mp4_nm @r tp O ==> Sm D_mp4 -> forall s p s' p' q,
  (s', p') <> (s, p) -> tp O @ 'label[mp4_nm] @r (Pf4 (ThmJ s p) '* Pf4 (ThmJ s' (impP p' q))) ==> Lf.
Proof. intros Hr s p s' p' q Hne. apply (gT2_refuses O _ _ _ _ Hr). rewrite T_mp_refused by exact Hne. reflexivity. Qed.
Theorem andI4_refusal : O @ andI4_nm @r tp O ==> Sm D_andI4 -> forall s p s' q,
  s' <> s -> tp O @ 'label[andI4_nm] @r (Pf4 (ThmJ s p) '* Pf4 (ThmJ s' q)) ==> Lf.
Proof. intros Hr s p s' q Hne. apply (gT2_refuses O _ _ _ _ Hr). rewrite T_andI_refused by exact Hne. reflexivity. Qed.
End Generators4.

(** Every generator is sound, at any ontology that declares the family: one theorem per arity. *)
Theorem generators4_sound : forall O,
  (forall r D, O @ Fk pf4_nm r @r tp O ==> Sm D -> D = D_Pf4 r) -> (forall r, O @ Fk pf4_nm r @r tp O ==> Sm (D_Pf4 r)) ->
  decl_sound O sym4_nm D_sym4 /\ decl_sound O tr4_nm D_tr4 /\ decl_sound O pre4_nm D_pre4 /\
  decl_sound O indN4_nm D_indN4 /\ decl_sound O bc4_nm D_bc4 /\
  decl_sound O andI4_nm D_andI4 /\ decl_sound O mp4_nm D_mp4.
Proof.
  intros O HO HA. repeat split; first [apply (gT1_decl_sound O HO HA)|apply (gT2_decl_sound O HO HA)].
Qed.

From Stdlib Require Import NArith.
Eval vm_compute in [r99.nsize pfg4_prog; r99.nsize gT1; r99.nsize gT2; r99.nsize (Ct2 tm_mp); r99.nsize (geT2 tm_mp);
  r99.nsize tm_mp; r99.nsize tm_andI; r99.nsize tm_tr; r99.nsize qtab4].

Definition r111_results := (pf4_decl_sound, chk_subQ, gT1_concrete, gT2_concrete, Ct1_concrete, Ct2_concrete,
  Pf4_holds_O, Pf4_intro_O, subQ_typed, gT1_decl_sound, gT2_decl_sound, gT1_type, gT2_type, gT1_refuses, gT2_refuses,
  (T_sym, T_tr, T_pre, T_indN, T_bc, T_andI, T_mp, T_tr_refused, T_pre_refused, T_mp_refused, T_andI_refused),
  (sym4_type, tr4_type, pre4_type, indN4_type, bc4_type, andI4_type, mp4_type),
  (trans4_mismatch, instance4_refusal, mp4_refusal, andI4_refusal), generators4_sound).
Print Assumptions r111_results.
