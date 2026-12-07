(** * r104 (2026-12-04): stage 4, the proof family Pf over judgements.
      Pf J = label[pf_name J],  pf_name J = Fk pf_nm (qT J),  pf_nm = Sm^99 Lf.
    A carrier K1 X is admitted at Fk pf_nm r when the tree checker chkSF (r103),
    run on the unquoted certificate dqT X, returns a fork equal to dqT r.
    Generators (names 100-104) for sym, trans, pre, indN, bcase: each is
    one rule of the table; its carrier builds the rule's certificate from the
    quoted certificates it receives, and its eliminator computes the result
    judgement from the argument types by the same rule. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans department.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require Import r1 r92 r97 r98 r101 r103.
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
Definition pf_nm : Combination := Nat.iter 99 Sm Lf.
Definition pf_name (J : Combination) : Combination := Fk pf_nm (qT J).
Definition Pf (J : Combination) : Combination := 'label[pf_name J].

(** The guard at Fk pf_nm r. *)
Definition pfg_prog : Combination := Eval cbv -[chkSF dqP equal] in to_tree (star "r" (star "F"
  (case3 (Ref "F") (Val 'KI) "u" (Val 'KI) "a" "X"
     (case3 (Ref "a")
        (case3 (Val chkSF @@ (Val dqP @@ Ref "X")) (Val 'KI) "u" (Val 'KI) "x" "y"
           (Val equal @@ fk (Ref "x") (Ref "y") @@ (Val dqP @@ Ref "r")))
        "u" (Val 'KI) "x" "y" (Val 'KI))))).
Definition pf_guard (r : Combination) : Combination := 'wait[pfg_prog, r].
Definition D_Pf (r : Combination) : Combination := pf_guard r '* thm_elim.

Definition pf_entry : Combination := Eval cbv -[get_par pf_nm pfg_prog thm_elim] in to_tree
  (star "n" (star "a"
    (''onStem1 (star "r" (Val Lf @@ (''wait[Val pfg_prog, Ref "r"] ''* Val thm_elim)))
       @@ (Val (get_par pf_nm) @@ Ref "n")))).

Local Opaque equal chkSF dqP qP get_par get_l get_r get_s.

Definition isFk (J : Combination) : bool := match J with Fk _ _ => true | _ => false end.

Lemma pf_guard_hit : forall r X, isFk (dqT r) = true -> chkS' (dqT X) = dqT r -> pf_guard r @ ('K1 X) ==> 'K.
Proof.
  intros r X Hf Hc. unfold pf_guard. apply wait_eval.
  pose proof (dqP_ok r) as K1. pose proof (dqP_ok X) as K2.
  pose proof (chkSF_ok (dqT X)) as K3. rewrite Hc in K3.
  destruct (dqT r) as [| |x y] eqn:Er; try discriminate.
  pose proof (equal_eq (Fk x y)) as K4. apply app2_inv in K4 as [e4 [K4 K5]].
  unfold pfg_prog; run.
Qed.

Local Ltac refute_guard H := unfold pfg_prog in H; repeat (crunch; detx).

Lemma pf_guard_inv : forall r F, pf_guard r @ F ==> 'K ->
  exists X, F = 'K1 X /\ isFk (dqT r) = true /\ chkS' (dqT X) = dqT r.
Proof.
  intros r F H. unfold pf_guard in H. apply wait_eval_inv in H.
  pose proof (dqP_ok r) as K1.
  destruct F as [|u|[|a1|a1 a2] X]; [refute_guard H|refute_guard H| |refute_guard H|refute_guard H].
  pose proof (dqP_ok X) as K2. pose proof (chkSF_ok (dqT X)) as K3.
  destruct (chkS' (dqT X)) as [|u|x y] eqn:EC; [refute_guard H|refute_guard H|].
  unfold pfg_prog in H. repeat (crunch; detx).
  match goal with He : equal @ ?a ==> ?e, He2 : ?e @ ?b ==> 'K |- _ =>
    assert (Heq : equal @ a @r b ==> 'K) by (eapply eval_appl; eassumption);
    destruct (combination_eq_dec a b) as [Eab|Hne];
    [|pose proof (eval_deterministic _ _ Heq _ (equal_neq _ _ Hne)) as Ek; discriminate Ek] end.
  exists X. rewrite <- Eab. auto.
Qed.

(** ** Each member of the family is sound: its eliminator refuses everything. *)
Lemma pf_decl_sound : forall O r, decl_sound O (Fk pf_nm r) (D_Pf r).
Proof.
  intros O r. apply decl_sound_by_typing_values. intros C U V _ HE.
  destruct (appl_inv _ _ _ _ HE) as [p [Hp Hq]].
  destruct (appl_inv _ _ _ _ Hp) as [p2 [Hp2 Hq2]].
  destruct (BigStep.typing.app2_inv _ _ _ _ Hp2) as [p3 [Hp3 Hq3]].
  pose proof (eval_deterministic _ _ Hp3 _ (elim_of_pair _ _)) as ->.
  assert (E1 : thm_elim @ Fk pf_nm r ==> 'K1 ('K1 Lf)) by (unfold thm_elim; evaluate).
  pose proof (eval_deterministic _ _ Hq3 _ E1) as ->.
  assert (E2 : ('K1 ('K1 Lf)) @ tp O ==> 'K1 Lf) by evaluate.
  pose proof (eval_deterministic _ _ Hq2 _ E2) as ->.
  assert (E3 : ('K1 Lf) @ U ==> Lf) by evaluate.
  pose proof (eval_deterministic _ _ Hq _ E3). discriminate.
Qed.

Lemma pf_entry_inv : forall n a D, pf_entry @ n @r a ==> Sm D -> exists r, n = Fk pf_nm r /\ D = D_Pf r.
Proof.
  intros n a D H; unfold pf_entry in H.
  pose proof (get_par_spec pf_nm n) as Hp.
  destruct (par_of pf_nm n) as [r|] eqn:Ep; cbn [opt] in Hp; crunch.
  eexists; split; [apply par_of_some; eassumption|reflexivity].
Qed.
Lemma pf_entry_hit : forall r a, pf_entry @ Fk pf_nm r @r a ==> Sm (D_Pf r).
Proof.
  intros r a; unfold pf_entry.
  pose proof (get_par_spec pf_nm (Fk pf_nm r)) as Hp; cbn [par_of] in Hp.
  destruct (combination_eq_dec pf_nm pf_nm); [|contradiction]; cbn [opt] in Hp.
  split2; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.
Lemma pf_entry_miss : forall n a, par_of pf_nm n = None -> pf_entry @ n @r a ==> Lf.
Proof.
  intros n a H; unfold pf_entry.
  pose proof (get_par_spec pf_nm n) as Hp; rewrite H in Hp; cbn [opt] in Hp.
  split2; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.
Lemma pf_entry_partial : forall n, exists p, pf_entry @ n ==> p.
Proof.
  intros n. destruct (par_of pf_nm n) as [r|] eqn:E.
  - apply par_of_some in E. subst n.
    destruct (appl_inv _ _ _ _ (pf_entry_hit r Lf)) as [p [Hp _]]. eexists; exact Hp.
  - destruct (appl_inv _ _ _ _ (pf_entry_miss n Lf E)) as [p [Hp _]]. eexists; exact Hp.
Qed.

Lemma pf_name_concrete : forall J, concreteb (pf_name J) = true.
Proof. intros J. unfold pf_name. cbn [concreteb label_pair negb andb pf_nm Nat.iter]. apply qT_concrete. Qed.

(** ** Extraction of rule parameters from the argument judgements *)
(** As instT, with one more operation: 6 = stem. *)
Fixpoint extT (tm L : Combination) : Combination :=
  match tm with
  | Fk Lf i => nthP i L
  | Fk (Sm Lf) c => c
  | Fk (Sm (Sm Lf)) (Fk a b) => Fk (extT a L) (extT b L)
  | Fk (Sm (Sm (Sm (Sm Lf)))) a => Lo (extT a L)
  | Fk (Sm (Sm (Sm (Sm (Sm Lf))))) a => Ro (extT a L)
  | Fk (Sm (Sm (Sm (Sm (Sm (Sm Lf)))))) a => St (extT a L)
  | _ => Lf
  end.
Local Opaque nthQ instQ1 nthQ1 ruleQ0 validJQ.
Definition ext_body : Combination := Eval cbv -[get_l get_r get_s nthQ] in to_tree
  (star "self" (star "tm" (star "P"
    (case3 (Ref "tm") none "u" none "k" "a"
     (case3 (Ref "k") (Val nthQ @@ Ref "a" @@ Ref "P") "k1"
      (case3 (Ref "k1") (Ref "a") "k2"
       (case3 (Ref "k2")
          (case3 (Ref "a") none "u" none "x" "y" (fk (Ref "self" @@ Ref "x" @@ Ref "P") (Ref "self" @@ Ref "y" @@ Ref "P")))
        "k3" (case3 (Ref "k3") none
        "k4" (case3 (Ref "k4") (Val get_l @@ (Ref "self" @@ Ref "a" @@ Ref "P"))
        "k5" (case3 (Ref "k5") (Val get_r @@ (Ref "self" @@ Ref "a" @@ Ref "P"))
        "k6" (case3 (Ref "k6") (Val get_s @@ (Ref "self" @@ Ref "a" @@ Ref "P")) "u" none "p" "q" none)
        "p" "q" none) "p" "q" none) "p" "q" none) "p" "q" none) "p" "q" none) "p" "q" none))))).
Definition extQ : Combination := Z ext_body.
Lemma extQ_ok : forall tm P, extQ @ tm @r P ==> extT tm P.
Proof.
  fix IH 1. intros tm P. apply Z2_fold; fold extQ.
  destruct tm as [|u|k a]; [unfold ext_body; run|unfold ext_body; run|].
  destruct k as [|k1|]; [pose proof (nthQ_ok a P) as N; sp2 N; unfold ext_body; run| |unfold ext_body; run].
  destruct k1 as [|k2|]; [unfold ext_body; run| |unfold ext_body; run].
  destruct k2 as [|k3|]; [|destruct k3 as [|k4|]; [|destruct k4 as [|k5|]; [|destruct k5 as [|k6|]; [|destruct k6|]|]|]|];
    cbn [extT]; try (unfold ext_body; run; fail).
  - destruct a as [|u|x y]; [unfold ext_body; run|unfold ext_body; run|].
    pose proof (IH x P) as A; pose proof (IH y P) as B; sp2 A; sp2 B. unfold ext_body; run.
  - pose proof (IH a P) as A; sp2 A. pose proof (get_l_spec (extT a P)). unfold ext_body; run.
  - pose proof (IH a P) as A; sp2 A. pose proof (get_r_spec (extT a P)). unfold ext_body; run.
  - pose proof (IH a P) as A; sp2 A. pose proof (get_s_spec (extT a P)). unfold ext_body; run.
Qed.
Local Opaque extQ.
Definition extQ1 : Combination := Eval cbv -[extQ] in to_tree
  (star "a" (case3 (Ref "a") none "u" none "tm" "P" (Val extQ @@ Ref "tm" @@ Ref "P"))).
Lemma extQ1_ok : forall tm P, extQ1 @ Fk tm P ==> extT tm P.
Proof. intros tm P. pose proof (extQ_ok tm P) as I1; sp2 I1. unfold extQ1; run. Qed.
Local Opaque extQ1.

(** Templates over the argument list L = Fk J1 (Fk J2 Lf). *)
Definition eV (i : nat) : Combination := Fk (tg 0) (tg i).
Definition eFK (a b : Combination) : Combination := Fk (tg 2) (Fk a b).
Definition eLO (a : Combination) : Combination := Fk (tg 4) a.
Definition eRO (a : Combination) : Combination := Fk (tg 5) a.
Definition eST (a : Combination) : Combination := Fk (tg 6) a.
Definition eNil : Combination := Fk (tg 1) Lf.
Definition ej1 (e : Combination) := eLO (eRO e).
Definition ej2 (e : Combination) := eLO (eRO (eRO e)).
Definition ej3 (e : Combination) := eRO (eRO (eRO e)).
Definition ecL (e : Combination) := eRO (eST (eLO e)).    (* f from comp f g *)
Fixpoint etup (xs : list Combination) : Combination := match xs with [] => eNil | x :: ys => eFK x (etup ys) end.
Definition args (J1 J2 : Combination) : Combination := Fk J1 (Fk J2 Lf).

(** The rule instance a generator applies, and its result judgement. *)
Definition gR (n : nat) (ext J1 J2 : Combination) : Combination := ruleV (tg n) (extT ext (args J1 J2)).

(** ** Quoted certificates built by the carriers *)
Definition Xq1 (n : nat) (QP x : Combination) : Combination := Fk (Fk (Sm (tg n)) (Fk (Fk QP (Fk (Fk x Lf) Lf)) Lf)) Lf.
Definition Xq2 (n : nat) (QP x1 x2 : Combination) : Combination :=
  Fk (Fk (Sm (tg n)) (Fk (Fk QP (Fk (Fk x1 x2) Lf)) Lf)) Lf.
Lemma qT_tg : forall n, qT (tg n) = tg n.
Proof. induction n; [reflexivity|]. change (tg (S n)) with (Sm (tg n)). cbn [qT]. rewrite IHn. reflexivity. Qed.
Lemma dqT_tg : forall n, dqT (tg n) = tg n.
Proof. induction n; [reflexivity|]. change (tg (S n)) with (Sm (tg n)). cbn [dqT]. rewrite IHn. reflexivity. Qed.
Lemma Xq1_q : forall n P c, Xq1 n (qT P) (qT c) = qT (Fk (Sm (tg n)) (Fk P (Fk c Lf))).
Proof. intros. cbn [qT]. rewrite qT_tg. reflexivity. Qed.
Lemma Xq2_q : forall n P c1 c2, Xq2 n (qT P) (qT c1) (qT c2) = qT (Fk (Sm (tg n)) (Fk P (Fk c1 c2))).
Proof. intros. cbn [qT]. rewrite qT_tg. reflexivity. Qed.
Lemma dqT_Xq1 : forall n P X, dqT (Xq1 n (qT P) X) = Fk (Sm (tg n)) (Fk P (Fk (dqT X) Lf)).
Proof. intros. cbn [Xq1 dqT]. rewrite dqT_tg, dqT_qT. reflexivity. Qed.
Lemma dqT_Xq2 : forall n P X1 X2, dqT (Xq2 n (qT P) X1 X2) = Fk (Sm (tg n)) (Fk P (Fk (dqT X1) (dqT X2))).
Proof. intros. cbn [Xq2 dqT]. rewrite dqT_tg, dqT_qT. reflexivity. Qed.

Definition qtab : Combination := qT tableT.

(** ** Unary generators: v = tagged[K1 x, Fk pf_nm r] *)
Definition gc1 (n : nat) (ext : Combination) : Combination := Eval cbv -[extQ1 ruleQ0 qP dqP get_r pf_nm qtab tg] in
  to_tree (star "v"
   ((star "J1" (star "P" (star "J"
       (BigStep.updates.tagger_t (fk (Val pf_nm) (Val qP @@ Ref "J"))
         @@ fk (Val Lf) (fk (fk (sm (Val (tg n))) (fk (fk (Val qP @@ Ref "P") (fk (fk (Ref "v" @@ Val Lf) (Val Lf)) (Val Lf))) (Val Lf))) (Val Lf)))
      @@ (Val get_r @@ (Val ruleQ0 @@ fk (Val dqP @@ (Val ('K1 qtab) @@ Ref "P")) (fk (Val (tg n)) (Ref "P")))))
     @@ (Val extQ1 @@ fk (Val ext) (fk (Ref "J1") (fk (Val Lf) (Val Lf))))))
    @@ (Val dqP @@ R4 (Ref "v")))).

Lemma tagged_R4 : forall x nm r, exists a b c, get_r @ 'tagged['K1 x, Fk nm r] ==> a /\ get_r @ a ==> b /\
  get_r @ b ==> c /\ get_r @ c ==> r.
Proof.
  intros x nm r.
  pose proof (get_r_spec ('tagged['K1 x, Fk nm r])) as R1; cbn [Ro] in R1.
  pose proof (get_r_spec ('S2['K, 'K1 (Fk nm r)])) as R2; cbn [Ro] in R2.
  pose proof (get_r_spec ('K1 (Fk nm r))) as R3'; cbn [Ro] in R3'.
  pose proof (get_r_spec (Fk nm r)) as R4'; cbn [Ro] in R4'.
  do 3 eexists. split; [exact R1|split; [exact R2|split; [exact R3'|exact R4']]].
Qed.

Lemma gc1_eval : forall n ext x r,
  let P := extT ext (args (dqT r) Lf) in
  gc1 n ext @ 'tagged['K1 x, Fk pf_nm r] ==> 'tagged['K1 (Xq1 n (qT P) x), Fk pf_nm (qT (Ro (gR n ext (dqT r) Lf)))].
Proof.
  intros n ext x r P. unfold gR. fold P.
  destruct (tagged_R4 x pf_nm r) as (a & b & c & G1 & G2 & G3 & G4).
  pose proof (dqP_ok r) as D. pose proof (extQ1_ok ext (args (dqT r) Lf)) as E. fold P in E.
  pose proof (dqP_ok qtab) as T. unfold qtab in T. rewrite dqT_qT in T.
  pose proof (ruleQ0_ok tableT (tg n) P) as RQ. rewrite ruleVt_table in RQ.
  pose proof (get_r_spec (ruleV (tg n) P)) as GR.
  pose proof (qP_ok P) as Q1. pose proof (qP_ok (Ro (ruleV (tg n) P))) as Q2.
  unfold gc1, Xq1, args. run.
Qed.

(** The unary eliminator at U = label[Fk pf_nm r]. *)
Definition ge1 (n : nat) (ext : Combination) : Combination := Eval cbv -[equal extQ1 ruleQ0 qP dqP get_r get_l pf_nm tableT tg] in
  to_tree (star "n" (star "a" (star "U"
   ((star "r" (star "J1" (star "R"
       (Val equal @@ Ref "U" @@ BigStep.updates.lab (fk (Val pf_nm) (Ref "r"))
         @@ (Val equal @@ (Val get_l @@ Ref "R") @@ fk (Ref "J1") (Val Lf)
               @@ sm (BigStep.updates.lab (fk (Val pf_nm) (Val qP @@ (Val get_r @@ Ref "R"))))
               @@ Val Lf)
         @@ Val Lf)
      @@ (Val ruleQ0 @@ fk (Val tableT) (fk (Val (tg n)) (Val extQ1 @@ fk (Val ext) (fk (Ref "J1") (fk (Val Lf) (Val Lf)))))))
     @@ (Val dqP @@ Ref "r")))
    @@ R3 (Ref "U"))))).

Definition gE1 (n : nat) (ext U : Combination) : Combination :=
  let r := R3c U in let J1 := dqT r in let R := gR n ext J1 Lf in
  if combination_eq_dec U ('label[Fk pf_nm r]) then
    (if combination_eq_dec (Lo R) (Fk J1 Lf) then Sm ('label[Fk pf_nm (qT (Ro R))]) else Lf)
  else Lf.

Lemma ge1_ok : forall n ext m a U, ge1 n ext @ m @r a @r U ==> gE1 n ext U.
Proof.
  intros n ext m a U. unfold gE1, R3c, gR.
  pose proof (get_r_spec U) as G1. pose proof (get_r_spec (Ro U)) as G2. pose proof (get_r_spec (Ro (Ro U))) as G3.
  set (r := Ro (Ro (Ro U))) in *.
  pose proof (dqP_ok r) as D.
  set (P := extT ext (args (dqT r) Lf)).
  pose proof (extQ1_ok ext (args (dqT r) Lf)) as E. fold P in E.
  pose proof (ruleQ0_ok tableT (tg n) P) as RQ. rewrite ruleVt_table in RQ.
  set (R := ruleV (tg n) P) in *.
  pose proof (get_l_spec R). pose proof (get_r_spec R) as GR. pose proof (qP_ok (Ro R)) as Q.
  pose proof (equal_bt U ('label[Fk pf_nm r])) as E1. sp2 E1.
  pose proof (equal_bt (Lo R) (Fk (dqT r) Lf)) as E2. sp2 E2.
  destruct (combination_eq_dec U _); destruct (combination_eq_dec (Lo R) _); cbn [bt] in *;
  unfold ge1, args in *; run.
Qed.

(** ** Binary generators: v = tagged[K1 x1, Fk pf_nm r1] * tagged[K1 x2, Fk pf_nm r2] *)
Definition gc2 (n : nat) (ext : Combination) : Combination := Eval cbv -[extQ1 ruleQ0 qP dqP get_r pf_nm qtab tg] in
  to_tree (star "v"
   ((star "p" (star "q"
     ((star "J1" (star "J2" (star "P" (star "J"
       (BigStep.updates.tagger_t (fk (Val pf_nm) (Val qP @@ Ref "J"))
         @@ fk (Val Lf) (fk (fk (sm (Val (tg n))) (fk (fk (Val qP @@ Ref "P")
              (fk (fk (Ref "p" @@ Val Lf) (Ref "q" @@ Val Lf)) (Val Lf))) (Val Lf))) (Val Lf)))
      @@ (Val get_r @@ (Val ruleQ0 @@ fk (Val dqP @@ (Val ('K1 qtab) @@ Ref "P")) (fk (Val (tg n)) (Ref "P")))))
     @@ (Val extQ1 @@ fk (Val ext) (fk (Ref "J1") (fk (Ref "J2") (Val Lf)))))))
    @@ (Val dqP @@ R4 (Ref "p")) @@ (Val dqP @@ R4 (Ref "q")))))
    @@ (Val 'fst @@ Ref "v") @@ (Val 'snd @@ Ref "v"))).

Lemma gc2_eval : forall n ext x1 r1 x2 r2,
  let P := extT ext (args (dqT r1) (dqT r2)) in
  gc2 n ext @ ('tagged['K1 x1, Fk pf_nm r1] '* 'tagged['K1 x2, Fk pf_nm r2])
    ==> 'tagged['K1 (Xq2 n (qT P) x1 x2), Fk pf_nm (qT (Ro (gR n ext (dqT r1) (dqT r2))))].
Proof.
  intros n ext x1 r1 x2 r2 P. unfold gR. fold P.
  pose proof (fst_pair ('tagged['K1 x1, Fk pf_nm r1]) ('tagged['K1 x2, Fk pf_nm r2])) as F1.
  pose proof (snd_pair ('tagged['K1 x1, Fk pf_nm r1]) ('tagged['K1 x2, Fk pf_nm r2])) as F2.
  destruct (tagged_R4 x1 pf_nm r1) as (a & b & c & G1 & G2 & G3 & G4).
  destruct (tagged_R4 x2 pf_nm r2) as (a' & b' & c' & H1 & H2 & H3 & H4).
  pose proof (dqP_ok r1) as D1. pose proof (dqP_ok r2) as D2.
  pose proof (extQ1_ok ext (args (dqT r1) (dqT r2))) as E. fold P in E.
  pose proof (dqP_ok qtab) as T. unfold qtab in T. rewrite dqT_qT in T.
  pose proof (ruleQ0_ok tableT (tg n) P) as RQ. rewrite ruleVt_table in RQ.
  pose proof (get_r_spec (ruleV (tg n) P)) as GR.
  pose proof (qP_ok P) as Q1. pose proof (qP_ok (Ro (ruleV (tg n) P))) as Q2.
  unfold gc2, Xq2, args. run.
Qed.

Definition ge2 (n : nat) (ext : Combination) : Combination :=
  Eval cbv -[equal extQ1 ruleQ0 qP dqP get_r get_l get_s pf_nm tableT tg] in
  to_tree (star "n" (star "a" (star "U"
   ((star "r1" (star "r2"
      ((star "J1" (star "J2"
         ((star "R"
            (Val equal @@ Ref "U" @@ (BigStep.updates.lab (fk (Val pf_nm) (Ref "r1")) ''* BigStep.updates.lab (fk (Val pf_nm) (Ref "r2")))
              @@ (Val equal @@ (Val get_l @@ Ref "R") @@ fk (Ref "J1") (Ref "J2")
                    @@ sm (BigStep.updates.lab (fk (Val pf_nm) (Val qP @@ (Val get_r @@ Ref "R"))))
                    @@ Val Lf)
              @@ Val Lf))
          @@ (Val ruleQ0 @@ fk (Val tableT) (fk (Val (tg n)) (Val extQ1 @@ fk (Val ext) (fk (Ref "J1") (fk (Ref "J2") (Val Lf)))))))))
       @@ (Val dqP @@ Ref "r1") @@ (Val dqP @@ Ref "r2"))))
    @@ XU1 @@ XU2)))).

Definition gE2 (n : nat) (ext U : Combination) : Combination :=
  let r1 := R3c (PU1 U) in let r2 := R3c (PU2 U) in
  let J1 := dqT r1 in let J2 := dqT r2 in let R := gR n ext J1 J2 in
  if combination_eq_dec U ('label[Fk pf_nm r1] '* 'label[Fk pf_nm r2]) then
    (if combination_eq_dec (Lo R) (Fk J1 J2) then Sm ('label[Fk pf_nm (qT (Ro R))]) else Lf)
  else Lf.

Lemma ge2_ok : forall n ext m a U, ge2 n ext @ m @r a @r U ==> gE2 n ext U.
Proof.
  intros n ext m a U. unfold gE2, PU1, PU2, R3c, gR.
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
  set (P := extT ext (args (dqT r1) (dqT r2))).
  pose proof (extQ1_ok ext (args (dqT r1) (dqT r2))) as E. fold P in E.
  pose proof (ruleQ0_ok tableT (tg n) P) as RQ. rewrite ruleVt_table in RQ.
  set (R := ruleV (tg n) P) in *.
  pose proof (get_l_spec R). pose proof (get_r_spec R) as GR. pose proof (qP_ok (Ro R)) as Q.
  pose proof (equal_bt U ('label[Fk pf_nm r1] '* 'label[Fk pf_nm r2])) as E1. sp2 E1.
  pose proof (equal_bt (Lo R) (Fk (dqT r1) (dqT r2))) as E2. sp2 E2.
  destruct (combination_eq_dec U _); destruct (combination_eq_dec (Lo R) _); cbn [bt] in *;
  unfold ge2, args in *; run.
Qed.

(** ** Facts used by the soundness proofs *)
Lemma ruleV_fork_valid : forall t P a J, ruleV t P = Fk a J -> validJ J = true.
Proof.
  intros t P a J H. unfold ruleV in H. destruct (validJ (Ro (instT (nthP t tableT) P))) eqn:V; [|discriminate].
  rewrite H in V. exact V.
Qed.
Lemma validJ_fork : forall J, validJ J = true -> isFk J = true.
Proof. intros [| |] H; [discriminate|discriminate|reflexivity]. Qed.
Lemma chkS'_fork_cert : forall X, isFk (chkS' (dqT X)) = true -> exists a b c, X = Fk (Fk a b) c.
Proof.
  intros X H. destruct X as [|u|[|u|a b] c]; cbn [dqT chkS' isFk] in H; try discriminate. eauto.
Qed.
Lemma concreteb_Sm_tg : forall n, concreteb (Sm (tg n)) = true.
Proof. induction n; [reflexivity|]. change (Sm (tg (S n))) with (Sm (Sm (tg n))). cbn [concreteb] in *. exact IHn. Qed.
Lemma tag_of_Sm_tg : forall n B, tag_of (Fk (Sm (tg n)) B) = None.
Proof. intros [|n] B; reflexivity. Qed.
Lemma tag_of_FkFk : forall u a b c, tag_of (Fk u (Fk (Fk a b) c)) = None.
Proof. intros u a b c. destruct u as [|u|]; try reflexivity. destruct u as [| |u1 u2]; try reflexivity. destruct u1; reflexivity. Qed.
Lemma label_pair_FkFk : forall u a b c, label_pair u (Fk (Fk a b) c) = false.
Proof. intros u a b c. destruct u as [|[|[| |]|]|]; reflexivity. Qed.
Lemma premOK_refl : forall p, premOK p p = true.
Proof. intros [| |]; cbn [premOK]; try reflexivity; apply ceq_iff; reflexivity. Qed.

(** ** At any ontology that declares the family *)
Section PfO.
Variable O : Combination.
Hypothesis HO : forall r D, O @ Fk pf_nm r @r tp O ==> Sm D -> D = D_Pf r.
Hypothesis HA : forall r, O @ Fk pf_nm r @r tp O ==> Sm (D_Pf r).
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

Lemma pf_inv_K1 : forall v r, v : 'label[Fk pf_nm r] ->
  exists x X, v = 'tagged['K1 x, Fk pf_nm r] /\ x : X /\ isFk (dqT r) = true /\ chkS' (dqT X) = dqT r.
Proof using HO.
  intros v r H. destruct (no_junk O v _ H) as [c [F [D [-> [Hc [HD HG]]]]]].
  rewrite (HO _ _ HD) in HG.
  destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [g [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  destruct (pf_guard_inv _ _ HG') as [X [-> [Hf Hr]]].
  destruct (type_Fk_inv O _ _ _ Hc) as [[n E]|[u1 [u2 [-> [_ [Hu1 [Hu2 _]]]]]]]; [discriminate|].
  apply (type_Lf_inv O) in Hu1. subst u1. exists u2, X. auto.
Qed.

(** A value of Pf[J] carries a certificate that chkS' accepts for J; J holds and its sorts are valid. *)
Theorem Pf_holds_O : forall v J, v : Pf J ->
  exists x X, v = 'tagged['K1 x, pf_name J] /\ x : X /\ chkS' (dqT X) = J /\ holdsJ J /\ validJ J = true.
Proof using HO.
  intros v J H. unfold Pf, pf_name in H.
  destruct (pf_inv_K1 v _ H) as [x [X [-> [Hx [Hf Hc]]]]]. rewrite dqT_qT in Hf, Hc.
  exists x, X. split; [reflexivity|]. split; [exact Hx|]. split; [exact Hc|].
  destruct (chkR'_sound _ _ (chkS'_chkR' (dqT X))) as [E|K]; rewrite Hc in E || rewrite Hc in K.
  - rewrite E in Hf. discriminate Hf.
  - exact K.
Qed.

Theorem Pf_intro_O : forall c J, chkS' c = J -> isFk J = true -> 'tagged['K1 (qT c), pf_name J] : Pf J.
Proof using HA.
  intros c J Hc Hf.
  apply (infer_tag O _ (pf_name J) ('K1 (qT c)) (D_Pf (qT J))).
  - apply concrete_is_self_typed. cbn [concreteb label_pair negb andb]. apply qT_concrete.
  - apply HA.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    apply pf_guard_hit; rewrite !dqT_qT; [exact Hf|exact Hc].
Qed.

Lemma Xq1_typed : forall n P x a b c, x : Fk (Fk a b) c ->
  'K1 (Xq1 n (qT P) x) : 'K1 (Xq1 n (qT P) (Fk (Fk a b) c)).
Proof.
  intros n P x a b c Hx. destruct (fork_value O x a b c Hx) as [y [z [-> _]]].
  unfold Xq1.
  apply infer_fork; [reflexivity|apply infer_leaf| |reflexivity].
  apply infer_fork; [reflexivity| |apply infer_leaf|reflexivity].
  apply infer_fork; [apply tag_of_Sm_tg|apply concrete_is_self_typed, concreteb_Sm_tg| |apply label_pair_FkFk].
  apply infer_fork; [reflexivity| |apply infer_leaf|reflexivity].
  apply infer_fork; [apply tag_of_FkFk|apply concrete_is_self_typed, qT_concrete| |apply label_pair_FkFk].
  apply infer_fork; [reflexivity| |apply infer_leaf|reflexivity].
  apply infer_fork; [reflexivity|exact Hx|apply infer_leaf|reflexivity].
Qed.
Lemma Xq2_typed : forall n P x1 x2 a b c X2, x1 : Fk (Fk a b) c -> x2 : X2 ->
  'K1 (Xq2 n (qT P) x1 x2) : 'K1 (Xq2 n (qT P) (Fk (Fk a b) c) X2).
Proof.
  intros n P x1 x2 a b c X2 Hx1 Hx2. destruct (fork_value O x1 a b c Hx1) as [y [z [-> _]]].
  unfold Xq2.
  apply infer_fork; [reflexivity|apply infer_leaf| |reflexivity].
  apply infer_fork; [reflexivity| |apply infer_leaf|reflexivity].
  apply infer_fork; [apply tag_of_Sm_tg|apply concrete_is_self_typed, concreteb_Sm_tg| |apply label_pair_FkFk].
  apply infer_fork; [reflexivity| |apply infer_leaf|reflexivity].
  apply infer_fork; [apply tag_of_FkFk|apply concrete_is_self_typed, qT_concrete| |apply label_pair_FkFk].
  apply infer_fork; [reflexivity| |apply infer_leaf|reflexivity].
  apply infer_fork; [reflexivity|exact Hx1|exact Hx2|reflexivity].
Qed.

(** The result of a generator is a value of the judgement its eliminator computed. *)
Lemma gen_result : forall n P X1 X2 J1 J2 J, ruleV (tg n) P = Fk (Fk J1 J2) J ->
  chkS' X1 = J1 -> (J2 = Lf /\ X2 = Lf \/ chkS' X2 = J2) ->
  chkS' (Fk (Sm (tg n)) (Fk P (Fk X1 X2))) = J /\ isFk J = true.
Proof.
  intros n P X1 X2 J1 J2 J ER H1 H2. split; [|exact (validJ_fork _ (ruleV_fork_valid _ _ _ _ ER))].
  cbn [chkS']. rewrite ER. rewrite H1, premOK_refl.
  destruct H2 as [[-> ->]|<-]; [reflexivity|rewrite premOK_refl; reflexivity].
Qed.

Definition D_g1 (n : nat) (ext : Combination) : Combination := guard1 (gc1 n ext) '* ge1 n ext.
Definition D_g2 (n : nat) (ext : Combination) : Combination := guard1 (gc2 n ext) '* ge2 n ext.

Theorem g1_decl_sound : forall n ext nm, concreteb (gc1 n ext) = true -> decl_sound O nm (D_g1 n ext).
Proof using HO HA.
  intros n ext nm Hcc k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec (gc1 n ext) C)) as E.
  destruct (combination_eq_dec (gc1 n ext) C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O) in Hc; [subst c|exact Hcc].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (ge1_ok _ _ _ _ U)) as EU.
  unfold gE1 in EU. set (r := R3c U) in *.
  destruct (combination_eq_dec U _) as [HU|]; [|discriminate].
  destruct (combination_eq_dec (Lo (gR n ext (dqT r) Lf)) _) as [HL|]; [|discriminate].
  injection EU as ->. rewrite HU in Hv.
  destruct (pf_inv_K1 v r Hv) as [x [X [-> [Hx [Hf Hr]]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (gc1_eval n ext x r)) as ->.
  set (P := extT ext (args (dqT r) Lf)) in *.
  assert (ER : gR n ext (dqT r) Lf = Fk (Fk (dqT r) Lf) (Ro (gR n ext (dqT r) Lf)))
    by (destruct (gR n ext (dqT r) Lf); cbn [Lo] in HL; [discriminate|discriminate|cbn [Ro]; rewrite HL; reflexivity]).
  set (J := Ro (gR n ext (dqT r) Lf)) in *. unfold gR in ER. fold P in ER.
  rewrite <- Hr in Hf. destruct (chkS'_fork_cert X Hf) as [a [b [c ->]]].
  destruct (gen_result n P (dqT (Fk (Fk a b) c)) Lf (dqT r) Lf J ER Hr (or_introl (conj eq_refl eq_refl))) as [Hc' HJ].
  apply (infer_tag O _ _ ('K1 (Xq1 n (qT P) (Fk (Fk a b) c))) (D_Pf (qT J))); [ |apply HA|].
  - apply Xq1_typed, Hx.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    apply pf_guard_hit; rewrite ?dqT_qT; [exact HJ|]. rewrite dqT_Xq1. exact Hc'.
Qed.

Theorem g2_decl_sound : forall n ext nm, concreteb (gc2 n ext) = true -> decl_sound O nm (D_g2 n ext).
Proof using HO HA.
  intros n ext nm Hcc k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec (gc2 n ext) C)) as E.
  destruct (combination_eq_dec (gc2 n ext) C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O) in Hc; [subst c|exact Hcc].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (ge2_ok _ _ _ _ U)) as EU.
  unfold gE2 in EU. set (r1 := R3c (PU1 U)) in *. set (r2 := R3c (PU2 U)) in *.
  destruct (combination_eq_dec U _) as [HU|]; [|discriminate].
  destruct (combination_eq_dec (Lo (gR n ext (dqT r1) (dqT r2))) _) as [HL|]; [|discriminate].
  injection EU as ->. rewrite HU in Hv.
  destruct (pair_type_inv O v _ _ Hv) as [v1 [v2 [-> [Hv1 Hv2]]]].
  destruct (pf_inv_K1 v1 r1 Hv1) as [x1 [X1 [-> [Hf1 [Hr1a Hr1]]]]].
  destruct (pf_inv_K1 v2 r2 Hv2) as [x2 [X2 [-> [Hx2 [Hf2 Hr2]]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (gc2_eval n ext x1 r1 x2 r2)) as ->.
  set (P := extT ext (args (dqT r1) (dqT r2))) in *.
  assert (ER : gR n ext (dqT r1) (dqT r2) = Fk (Fk (dqT r1) (dqT r2)) (Ro (gR n ext (dqT r1) (dqT r2))))
    by (destruct (gR n ext (dqT r1) (dqT r2)); cbn [Lo] in HL; [discriminate|discriminate|cbn [Ro]; rewrite HL; reflexivity]).
  set (J := Ro (gR n ext (dqT r1) (dqT r2))) in *. unfold gR in ER. fold P in ER.
  rewrite <- Hr1 in Hr1a. destruct (chkS'_fork_cert X1 Hr1a) as [a [b [c ->]]].
  destruct (gen_result n P (dqT (Fk (Fk a b) c)) (dqT X2) (dqT r1) (dqT r2) J ER Hr1 (or_intror Hr2)) as [Hc' HJ].
  apply (infer_tag O _ _ ('K1 (Xq2 n (qT P) (Fk (Fk a b) c) X2)) (D_Pf (qT J))); [ |apply HA|].
  - apply Xq2_typed; assumption.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    apply pf_guard_hit; rewrite ?dqT_qT; [exact HJ|]. rewrite dqT_Xq2. exact Hc'.
Qed.
End PfO.

(** ** Type theorems for generators, at any ontology with the generator's row *)
Lemma gE1_at : forall n ext J1, gE1 n ext (Pf J1) =
  if combination_eq_dec (Lo (gR n ext J1 Lf)) (Fk J1 Lf) then Sm (Pf (Ro (gR n ext J1 Lf))) else Lf.
Proof.
  intros n ext J1. unfold gE1, R3c, Pf, pf_name. cbn [Ro]. rewrite dqT_qT.
  destruct (combination_eq_dec _ _) as [_|n0]; [reflexivity|contradiction].
Qed.
Lemma gE2_at : forall n ext J1 J2, gE2 n ext (Pf J1 '* Pf J2) =
  if combination_eq_dec (Lo (gR n ext J1 J2)) (Fk J1 J2) then Sm (Pf (Ro (gR n ext J1 J2))) else Lf.
Proof.
  intros n ext J1 J2. unfold gE2, PU1, PU2, R3c, Pf, pf_name. cbn [Lo Ro]. rewrite !dqT_qT.
  destruct (combination_eq_dec _ _) as [_|n0]; [reflexivity|contradiction].
Qed.

Section GenTypes.
Variable O : Combination.

Theorem g1_type : forall n ext nm J1 J, O @ nm @r tp O ==> Sm (D_g1 n ext) ->
  gR n ext J1 Lf = Fk (Fk J1 Lf) J -> tp O @ 'label[nm] @r Pf J1 ==> Sm (Pf J).
Proof.
  intros n ext nm J1 J Hrow HR. eapply tp_abs; [exact Hrow|]. apply elim_of_fwd.
  pose proof (ge1_ok n ext nm (tp O) (Pf J1)) as E. rewrite gE1_at, HR in E. cbn [Lo Ro] in E.
  destruct (combination_eq_dec _ _) as [_|n0]; [exact E|contradiction].
Qed.
Theorem g1_refuses : forall n ext nm J1, O @ nm @r tp O ==> Sm (D_g1 n ext) ->
  Lo (gR n ext J1 Lf) <> Fk J1 Lf -> tp O @ 'label[nm] @r Pf J1 ==> Lf.
Proof.
  intros n ext nm J1 Hrow HL. eapply tp_abs; [exact Hrow|]. apply elim_of_fwd.
  pose proof (ge1_ok n ext nm (tp O) (Pf J1)) as E. rewrite gE1_at in E.
  destruct (combination_eq_dec _ _) as [e|_]; [contradiction|exact E].
Qed.
Theorem g2_type : forall n ext nm J1 J2 J, O @ nm @r tp O ==> Sm (D_g2 n ext) ->
  gR n ext J1 J2 = Fk (Fk J1 J2) J -> tp O @ 'label[nm] @r (Pf J1 '* Pf J2) ==> Sm (Pf J).
Proof.
  intros n ext nm J1 J2 J Hrow HR. eapply tp_abs; [exact Hrow|]. apply elim_of_fwd.
  pose proof (ge2_ok n ext nm (tp O) (Pf J1 '* Pf J2)) as E. rewrite gE2_at, HR in E. cbn [Lo Ro] in E.
  destruct (combination_eq_dec _ _) as [_|n0]; [exact E|contradiction].
Qed.
Theorem g2_refuses : forall n ext nm J1 J2, O @ nm @r tp O ==> Sm (D_g2 n ext) ->
  Lo (gR n ext J1 J2) <> Fk J1 J2 -> tp O @ 'label[nm] @r (Pf J1 '* Pf J2) ==> Lf.
Proof.
  intros n ext nm J1 J2 Hrow HL. eapply tp_abs; [exact Hrow|]. apply elim_of_fwd.
  pose proof (ge2_ok n ext nm (tp O) (Pf J1 '* Pf J2)) as E. rewrite gE2_at in E.
  destruct (combination_eq_dec _ _) as [e|_]; [contradiction|exact E].
Qed.
End GenTypes.

(** ** The five generators *)
Definition eA : Combination := eV 0.
Definition eB : Combination := eV 1.
Definition ext_sym : Combination := etup [ej1 eA; ej2 eA; ej3 eA].
Definition ext_tr : Combination := etup [ej1 eA; ej2 eA; ej3 eA; ej3 eB].
Definition ext_pre : Combination := etup [ej1 eB; ej2 eB; ej1 eA; ej2 eA; ej3 eA].
Definition ext_ind : Combination := etup [ej1 eA; ecL (ej2 eA); ej3 eA; ecL (ej3 eB)].
Definition ext_bc : Combination := etup [ej1 eA; ecL (ej2 eA); ej3 eA; ej3 eB].

Definition sym_nm : Combination := Nat.iter 100 Sm Lf.
Definition tr_nm : Combination := Nat.iter 101 Sm Lf.
Definition pre_nm : Combination := Nat.iter 102 Sm Lf.
Definition indN_nm : Combination := Nat.iter 103 Sm Lf.
Definition bc_nm : Combination := Nat.iter 104 Sm Lf.

Definition D_sym := D_g1 1 ext_sym.
Definition D_tr := D_g2 2 ext_tr.
Definition D_pre := D_g2 5 ext_pre.
Definition D_indN := D_g2 20 ext_ind.
Definition D_bc := D_g2 21 ext_bc.

Lemma gc_sym_concrete : concreteb (gc1 1 ext_sym) = true. Proof. vm_compute. reflexivity. Qed.
Lemma gc_tr_concrete : concreteb (gc2 2 ext_tr) = true. Proof. vm_compute. reflexivity. Qed.
Lemma gc_pre_concrete : concreteb (gc2 5 ext_pre) = true. Proof. vm_compute. reflexivity. Qed.
Lemma gc_indN_concrete : concreteb (gc2 20 ext_ind) = true. Proof. vm_compute. reflexivity. Qed.
Lemma gc_bc_concrete : concreteb (gc2 21 ext_bc) = true. Proof. vm_compute. reflexivity. Qed.

(** What each rule computes from well-formed argument judgements. *)
Lemma gR_sym : forall s f g, validS s = true ->
  gR 1 ext_sym (EqJ s f g) Lf = Fk (Fk (EqJ s f g) Lf) (EqJ s g f).
Proof. intros s f g H. unfold gR, ruleV. rewrite table_spec. cbn. rewrite H. reflexivity. Qed.
Lemma gR_tr : forall s f g h, validS s = true ->
  gR 2 ext_tr (EqJ s f g) (EqJ s g h) = Fk (Fk (EqJ s f g) (EqJ s g h)) (EqJ s f h).
Proof. intros s f g h H. unfold gR, ruleV. rewrite table_spec. cbn. rewrite H. reflexivity. Qed.
Lemma gR_pre : forall s f g s' M, validS s' = true ->
  gR 5 ext_pre (EqJ s f g) (TotJ s' M s) = Fk (Fk (EqJ s f g) (TotJ s' M s)) (EqJ s' (comp f M) (comp g M)).
Proof. intros s f g s' M H. unfold gR, ruleV. rewrite table_spec. cbn. rewrite H. reflexivity. Qed.
Lemma gR_indN : forall p f b h, validS p = true ->
  gR 20 ext_ind (EqJ p (comp f (at0 zero)) b) (EqJ (Fk sN p) (comp f stepNm) (comp h (withI f)))
  = Fk (Fk (EqJ p (comp f (at0 zero)) b) (EqJ (Fk sN p) (comp f stepNm) (comp h (withI f))))
       (EqJ (Fk sN p) f (recN b h)).
Proof. intros p f b h H. unfold gR, ruleV. rewrite table_spec. cbn. rewrite H. reflexivity. Qed.
Lemma gR_bc : forall p f G H, validS p = true ->
  gR 21 ext_bc (EqJ p (comp f (at0 tt)) G) (EqJ p (comp f (at0 ff)) H)
  = Fk (Fk (EqJ p (comp f (at0 tt)) G) (EqJ p (comp f (at0 ff)) H)) (EqJ (Fk sB p) f (bcase G H)).
Proof. intros p f G H Hp. unfold gR, ruleV. rewrite table_spec. cbn. rewrite Hp. reflexivity. Qed.
(** trans and pre on arguments that do not fit: the premise the rule expects. *)
Lemma gR_tr_any : forall s f g s2 g2 h, validS s = true ->
  Lo (gR 2 ext_tr (EqJ s f g) (EqJ s2 g2 h)) = Fk (EqJ s f g) (EqJ s g h).
Proof. intros s f g s2 g2 h H. unfold gR, ruleV. rewrite table_spec. cbn. rewrite H. reflexivity. Qed.
Lemma gR_pre_any : forall s f g s' M s2, validS s' = true ->
  Lo (gR 5 ext_pre (EqJ s f g) (TotJ s' M s2)) = Fk (EqJ s f g) (TotJ s' M s).
Proof. intros s f g s' M s2 H. unfold gR, ruleV. rewrite table_spec. cbn. rewrite H. reflexivity. Qed.

Section Generators.
Variable O : Combination.

Theorem sym_type : O @ sym_nm @r tp O ==> Sm D_sym -> forall s f g, validS s = true ->
  tp O @ 'label[sym_nm] @r Pf (EqJ s f g) ==> Sm (Pf (EqJ s g f)).
Proof. intros Hr s f g H. exact (g1_type O _ _ _ _ _ Hr (gR_sym s f g H)). Qed.
Theorem tr_type : O @ tr_nm @r tp O ==> Sm D_tr -> forall s f g h, validS s = true ->
  tp O @ 'label[tr_nm] @r (Pf (EqJ s f g) '* Pf (EqJ s g h)) ==> Sm (Pf (EqJ s f h)).
Proof. intros Hr s f g h H. exact (g2_type O _ _ _ _ _ _ Hr (gR_tr s f g h H)). Qed.
(** The instance generator: Pf[EqJ s f g] * Pf[TotJ s' M s] -> Pf[EqJ s' (f o M) (g o M)]. *)
Theorem pre_type : O @ pre_nm @r tp O ==> Sm D_pre -> forall s f g s' M, validS s' = true ->
  tp O @ 'label[pre_nm] @r (Pf (EqJ s f g) '* Pf (TotJ s' M s)) ==> Sm (Pf (EqJ s' (comp f M) (comp g M))).
Proof. intros Hr s f g s' M H. exact (g2_type O _ _ _ _ _ _ Hr (gR_pre s f g s' M H)). Qed.
Theorem indN_type : O @ indN_nm @r tp O ==> Sm D_indN -> forall p f b h, validS p = true ->
  tp O @ 'label[indN_nm] @r (Pf (EqJ p (comp f (at0 zero)) b) '* Pf (EqJ (Fk sN p) (comp f stepNm) (comp h (withI f))))
    ==> Sm (Pf (EqJ (Fk sN p) f (recN b h))).
Proof. intros Hr p f b h H. exact (g2_type O _ _ _ _ _ _ Hr (gR_indN p f b h H)). Qed.
Theorem bc_type : O @ bc_nm @r tp O ==> Sm D_bc -> forall p f G H, validS p = true ->
  tp O @ 'label[bc_nm] @r (Pf (EqJ p (comp f (at0 tt)) G) '* Pf (EqJ p (comp f (at0 ff)) H))
    ==> Sm (Pf (EqJ (Fk sB p) f (bcase G H))).
Proof. intros Hr p f G H Hp. exact (g2_type O _ _ _ _ _ _ Hr (gR_bc p f G H Hp)). Qed.

(** trans with mismatched middles has no type. *)
Theorem trans_mismatch : O @ tr_nm @r tp O ==> Sm D_tr -> forall s f g s2 g2 h, validS s = true ->
  EqJ s2 g2 h <> EqJ s g h -> tp O @ 'label[tr_nm] @r (Pf (EqJ s f g) '* Pf (EqJ s2 g2 h)) ==> Lf.
Proof.
  intros Hr s f g s2 g2 h H Hne. apply (g2_refuses O _ _ _ _ _ Hr). rewrite gR_tr_any by exact H.
  intro E. apply Hne. injection E; intros; subst; reflexivity.
Qed.
(** An instance through a map whose target is not the sort of the equation has no type. *)
Theorem instance_refusal : O @ pre_nm @r tp O ==> Sm D_pre -> forall s f g s' M s2, validS s' = true ->
  s2 <> s -> tp O @ 'label[pre_nm] @r (Pf (EqJ s f g) '* Pf (TotJ s' M s2)) ==> Lf.
Proof.
  intros Hr s f g s' M s2 H Hne. apply (g2_refuses O _ _ _ _ _ Hr). rewrite gR_pre_any by exact H.
  intro E. apply Hne. injection E; intros; subst; reflexivity.
Qed.
End Generators.

(** Each generator is sound, at any ontology that declares the family. *)
Theorem generators_sound : forall O,
  (forall r D, O @ Fk pf_nm r @r tp O ==> Sm D -> D = D_Pf r) -> (forall r, O @ Fk pf_nm r @r tp O ==> Sm (D_Pf r)) ->
  decl_sound O sym_nm D_sym /\ decl_sound O tr_nm D_tr /\ decl_sound O pre_nm D_pre /\
  decl_sound O indN_nm D_indN /\ decl_sound O bc_nm D_bc.
Proof.
  intros O HO HA. repeat split.
  - apply (g1_decl_sound O HO HA), gc_sym_concrete.
  - apply (g2_decl_sound O HO HA), gc_tr_concrete.
  - apply (g2_decl_sound O HO HA), gc_pre_concrete.
  - apply (g2_decl_sound O HO HA), gc_indN_concrete.
  - apply (g2_decl_sound O HO HA), gc_bc_concrete.
Qed.

(** ** Pf types for the examples: values built from r102's certificates *)
From Reflect Require r99 r100 r102.
Section Examples.
Variable O : Combination.
Hypothesis HA : forall r, O @ Fk pf_nm r @r tp O ==> Sm (D_Pf r).

Theorem x0_Pf : infer O @ 'tagged['K1 (qT r102.cert_x0'), pf_name (EqJ sN 'I r102.plus0N)] ==> Sm (Pf (EqJ sN 'I r102.plus0N)).
Proof using HA. apply (Pf_intro_O O HA); [exact r102.cert_x0'_check|reflexivity]. Qed.
Theorem notnot_Pf : infer O @ 'tagged['K1 (qT (r99.crt r100.pf_notnot)), pf_name (EqJ sB (comp r100.notB r100.notB) 'I)]
  ==> Sm (Pf (EqJ sB (comp r100.notB r100.notB) 'I)).
Proof using HA. apply (Pf_intro_O O HA); [exact r102.notnot_check'|reflexivity]. Qed.
End Examples.

From Stdlib Require Import NArith.
Eval vm_compute in [r99.nsize pfg_prog; r99.nsize (gc1 1 ext_sym); r99.nsize (gc2 2 ext_tr); r99.nsize (ge2 2 ext_tr);
  r99.nsize extQ; r99.nsize qtab].

Definition r104_results := (pf_decl_sound, Pf_holds_O, Pf_intro_O, g1_decl_sound, g2_decl_sound, generators_sound,
  sym_type, tr_type, pre_type, indN_type, bc_type, trans_mismatch, instance_refusal,
  x0_Pf, notnot_Pf).
Print Assumptions r104_results.
