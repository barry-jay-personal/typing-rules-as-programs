(** * r115 (2026-12-04): templates with quoted parameters.
    r111's templates read their parameters off the argument judgements.  Here a
    generator's argument also carries a QUOTED parameter qT X, concrete and so
    its own type: the argument is
        qT X                                (no premise)
        qT X '* Pf4 J1                      (one premise)
        qT X '* (Pf4 J1 '* Pf4 J2)          (two premises)
    and the template is extracted (r110's extT4) from the list E = Fk X H,
    where H is the list of premise judgements; the holes of the template read
    H only (index 0, 1), never X, so a quoted parameter proves nothing.
    - eliminator geQk tm: reads X = dqT of the quote in the argument TYPE,
      checks that it is a quotation (U = qT X '* ...), and returns
      Pf4 R with R = chkH H (extT4 tm (Fk X H)) if R is a fork, else no type.
    - carrier CQk tm = comp gQk (pr (K1 (qT tm)) I): a fixed body applied to
      the quoted template; it fills the holes with the argument certificates.
    Soundness (gQk_decl_sound) and concreteness (CQk_concrete) are proved
    once, for every template, with no side condition: as in r111, by
    chk_subQ / tmpl_result, plus concrete_type_forces for the quote. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans department.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require r85.
From Reflect Require Import r1 r92 r97 r98 r99 r101 r103 r104 r108 r109 r110 r111.
Open Scope string_scope.

Local Notation Lo := BigStep.functions.left_of.
Local Notation Ro := BigStep.functions.right_of.
Local Notation St := BigStep.updates.stem_of.
Local Notation get_s := BigStep.updates.get_s.

Local Ltac sp2 H := destruct (appl_inv _ _ _ _ H) as (? & ? & ?); clear H.
Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].

Local Opaque equal chkSF4 chkHF dqP qP get_par get_l get_r get_s extQ4_1 subQF.

(** ** Extraction lists: the quoted parameter first, then the premise judgements *)
Definition E0 (X : Combination) : Combination := Fk X Lf.
Definition E1 (X J1 : Combination) : Combination := Fk X (L1 J1).
Definition E2 (X J1 J2 : Combination) : Combination := Fk X (L2 J1 J2).

(** ** The carrier bodies *)
Definition gQ0 : Combination := Eval cbv -[extQ4_1 chkHF subQF qP dqP get_r pf4_nm qtab4] in
  to_tree (star "a"
   ((star "tm" (star "x"
      ((star "c"
          (BigStep.updates.tagger_t (fk (Val pf4_nm)
             (Val qP @@ (Val chkHF @@ fk (Val dqP @@ (Val ('K1 qtab4) @@ Ref "c")) (fk (Val Lf) (Ref "c")))))
            @@ fk (Val Lf) (Val subQF @@ fk (Val Lf) (Ref "c"))))
        @@ (Val extQ4_1 @@ fk (Ref "tm") (fk (Val dqP @@ Ref "x") (Val Lf))))))
    @@ (Val dqP @@ (Val 'fst @@ Ref "a")) @@ (Val 'snd @@ Ref "a"))).

Definition gQ1 : Combination := Eval cbv -[extQ4_1 chkHF subQF qP dqP get_r pf4_nm qtab4] in
  to_tree (star "a"
   ((star "tm" (star "x" (star "v"
      ((star "H"
         ((star "c"
            (BigStep.updates.tagger_t (fk (Val pf4_nm)
               (Val qP @@ (Val chkHF @@ fk (Val dqP @@ (Val ('K1 qtab4) @@ Ref "c")) (fk (Ref "H") (Ref "c")))))
              @@ fk (Val Lf) (Val subQF @@ fk (fk (Ref "v" @@ Val Lf) (Val Lf)) (Ref "c"))))
          @@ (Val extQ4_1 @@ fk (Ref "tm") (fk (Val dqP @@ Ref "x") (Ref "H")))))
       @@ fk (Val dqP @@ R4 (Ref "v")) (Val Lf)))))
    @@ (Val dqP @@ (Val 'fst @@ Ref "a")) @@ (Val 'fst @@ (Val 'snd @@ Ref "a"))
    @@ (Val 'snd @@ (Val 'snd @@ Ref "a")))).

Definition gQ2 : Combination := Eval cbv -[extQ4_1 chkHF subQF qP dqP get_r pf4_nm qtab4] in
  to_tree (star "a"
   ((star "tm" (star "x" (star "p" (star "q"
      ((star "H"
         ((star "c"
            (BigStep.updates.tagger_t (fk (Val pf4_nm)
               (Val qP @@ (Val chkHF @@ fk (Val dqP @@ (Val ('K1 qtab4) @@ Ref "c")) (fk (Ref "H") (Ref "c")))))
              @@ fk (Val Lf) (Val subQF @@ fk (fk (Ref "p" @@ Val Lf) (fk (Ref "q" @@ Val Lf) (Val Lf))) (Ref "c"))))
          @@ (Val extQ4_1 @@ fk (Ref "tm") (fk (Val dqP @@ Ref "x") (Ref "H")))))
       @@ fk (Val dqP @@ R4 (Ref "p")) (fk (Val dqP @@ R4 (Ref "q")) (Val Lf)))))))
    @@ (Val dqP @@ (Val 'fst @@ Ref "a")) @@ (Val 'fst @@ (Val 'snd @@ Ref "a"))
    @@ (Val 'fst @@ (Val 'snd @@ (Val 'snd @@ Ref "a"))) @@ (Val 'snd @@ (Val 'snd @@ (Val 'snd @@ Ref "a"))))).

Lemma gQ0_concrete : concreteb gQ0 = true. Proof. vm_compute. reflexivity. Qed.
Lemma gQ1_concrete : concreteb gQ1 = true. Proof. vm_compute. reflexivity. Qed.
Lemma gQ2_concrete : concreteb gQ2 = true. Proof. vm_compute. reflexivity. Qed.

Lemma gQ0_eval : forall tm X,
  gQ0 @ (qT tm '* qT X)
    ==> 'tagged['K1 (subQ Lf (extT4 tm (E0 X))), Fk pf4_nm (qT (chkH Lf (extT4 tm (E0 X))))].
Proof.
  intros tm X. set (c := extT4 tm (E0 X)).
  pose proof (fst_pair (qT tm) (qT X)) as F1. pose proof (snd_pair (qT tm) (qT X)) as F2.
  pose proof (dqP_ok (qT tm)) as D0. rewrite dqT_qT in D0.
  pose proof (dqP_ok (qT X)) as DX. rewrite dqT_qT in DX.
  pose proof (extQ4_1_ok tm (E0 X)) as E. fold c in E.
  pose proof (dqP_ok qtab4) as T. unfold qtab4 in T. rewrite dqT_qT in T.
  pose proof (chkHF_ok tableT4 Lf c) as K. change (chkHt tableT4 Lf c) with (chkH Lf c) in K.
  pose proof (qP_ok (chkH Lf c)) as Q. pose proof (subQF_ok Lf c) as S.
  unfold gQ0, E0 in *. run.
Qed.

Lemma gQ1_eval : forall tm X x r,
  gQ1 @ (qT tm '* (qT X '* 'tagged['K1 x, Fk pf4_nm r]))
    ==> 'tagged['K1 (subQ (Fk x Lf) (extT4 tm (E1 X (dqT r)))),
                 Fk pf4_nm (qT (chkH (L1 (dqT r)) (extT4 tm (E1 X (dqT r)))))].
Proof.
  intros tm X x r. set (H := L1 (dqT r)). set (c := extT4 tm (E1 X (dqT r))).
  set (v := qT X '* 'tagged['K1 x, Fk pf4_nm r]).
  pose proof (fst_pair (qT tm) v) as F1. pose proof (snd_pair (qT tm) v) as F2.
  pose proof (fst_pair (qT X) ('tagged['K1 x, Fk pf4_nm r])) as F3.
  pose proof (snd_pair (qT X) ('tagged['K1 x, Fk pf4_nm r])) as F4.
  unfold v in *.
  pose proof (dqP_ok (qT tm)) as D0. rewrite dqT_qT in D0.
  pose proof (dqP_ok (qT X)) as DX. rewrite dqT_qT in DX.
  destruct (tagged_R4 x pf4_nm r) as (a & b & c' & G1 & G2 & G3 & G4).
  pose proof (dqP_ok r) as D.
  pose proof (extQ4_1_ok tm (E1 X (dqT r))) as E. fold c in E.
  pose proof (dqP_ok qtab4) as T. unfold qtab4 in T. rewrite dqT_qT in T.
  pose proof (chkHF_ok tableT4 H c) as K. change (chkHt tableT4 H c) with (chkH H c) in K.
  pose proof (qP_ok (chkH H c)) as Q. pose proof (subQF_ok (Fk x Lf) c) as S.
  unfold gQ1, H, E1, L1 in *. run.
Qed.

Lemma gQ2_eval : forall tm X x1 r1 x2 r2,
  gQ2 @ (qT tm '* (qT X '* ('tagged['K1 x1, Fk pf4_nm r1] '* 'tagged['K1 x2, Fk pf4_nm r2])))
    ==> 'tagged['K1 (subQ (Fk x1 (Fk x2 Lf)) (extT4 tm (E2 X (dqT r1) (dqT r2)))),
                 Fk pf4_nm (qT (chkH (L2 (dqT r1) (dqT r2)) (extT4 tm (E2 X (dqT r1) (dqT r2)))))].
Proof.
  intros tm X x1 r1 x2 r2. set (H := L2 (dqT r1) (dqT r2)). set (c := extT4 tm (E2 X (dqT r1) (dqT r2))).
  set (w := 'tagged['K1 x1, Fk pf4_nm r1] '* 'tagged['K1 x2, Fk pf4_nm r2]).
  set (v := qT X '* w).
  pose proof (fst_pair (qT tm) v) as F1. pose proof (snd_pair (qT tm) v) as F2.
  pose proof (fst_pair (qT X) w) as F3. pose proof (snd_pair (qT X) w) as F4.
  pose proof (fst_pair ('tagged['K1 x1, Fk pf4_nm r1]) ('tagged['K1 x2, Fk pf4_nm r2])) as F5.
  pose proof (snd_pair ('tagged['K1 x1, Fk pf4_nm r1]) ('tagged['K1 x2, Fk pf4_nm r2])) as F6.
  unfold v, w in *.
  pose proof (dqP_ok (qT tm)) as D0. rewrite dqT_qT in D0.
  pose proof (dqP_ok (qT X)) as DX. rewrite dqT_qT in DX.
  destruct (tagged_R4 x1 pf4_nm r1) as (a & b & c1 & G1 & G2 & G3 & G4).
  destruct (tagged_R4 x2 pf4_nm r2) as (a' & b' & c1' & H1 & H2 & H3 & H4).
  pose proof (dqP_ok r1) as D1. pose proof (dqP_ok r2) as D2.
  pose proof (extQ4_1_ok tm (E2 X (dqT r1) (dqT r2))) as E. fold c in E.
  pose proof (dqP_ok qtab4) as T. unfold qtab4 in T. rewrite dqT_qT in T.
  pose proof (chkHF_ok tableT4 H c) as K. change (chkHt tableT4 H c) with (chkH H c) in K.
  pose proof (qP_ok (chkH H c)) as Q. pose proof (subQF_ok (Fk x1 (Fk x2 Lf)) c) as S.
  unfold gQ2, H, E2, L2 in *. run.
Qed.

(** The carrier of a template: the fixed body composed with the quoted template. *)
Definition CQ0 (tm : Combination) : Combination := comp gQ0 (pr ('K1 (qT tm)) 'I).
Definition CQ1 (tm : Combination) : Combination := comp gQ1 (pr ('K1 (qT tm)) 'I).
Definition CQ2 (tm : Combination) : Combination := comp gQ2 (pr ('K1 (qT tm)) 'I).
Lemma CQ0_concrete : forall tm, concreteb (CQ0 tm) = true.
Proof. intros tm. unfold CQ0. rewrite concreteb_comp_pr, gQ0_concrete, qT_concrete. reflexivity. Qed.
Lemma CQ1_concrete : forall tm, concreteb (CQ1 tm) = true.
Proof. intros tm. unfold CQ1. rewrite concreteb_comp_pr, gQ1_concrete, qT_concrete. reflexivity. Qed.
Lemma CQ2_concrete : forall tm, concreteb (CQ2 tm) = true.
Proof. intros tm. unfold CQ2. rewrite concreteb_comp_pr, gQ2_concrete, qT_concrete. reflexivity. Qed.

(** ** The eliminators *)
Definition geQ0 (tm : Combination) : Combination :=
  Eval cbv -[equal extQ4_1 chkHF qP dqP get_r get_l get_s pf4_nm tableT4] in
  to_tree (star "n" (star "a" (star "U"
   ((star "x"
     ((star "R"
       (Val equal @@ Ref "U" @@ (Val qP @@ (Val dqP @@ Ref "x"))
         @@ (case3 (Ref "R") (Val Lf) "u" (Val Lf) "xa" "ya"
               (sm (BigStep.updates.lab (fk (Val pf4_nm) (Val qP @@ Ref "R")))))
         @@ Val Lf))
      @@ (Val chkHF @@ fk (Val tableT4) (fk (Val Lf) (Val extQ4_1 @@ fk (Val tm) (fk (Val dqP @@ Ref "x") (Val Lf)))))))
    @@ Ref "U")))).

Definition gEQ0 (tm U : Combination) : Combination :=
  let X := dqT U in let R := chkH Lf (extT4 tm (E0 X)) in
  if combination_eq_dec U (qT X) then
    match R with Fk _ _ => Sm ('label[Fk pf4_nm (qT R)]) | _ => Lf end
  else Lf.

Lemma geQ0_ok : forall tm m a U, geQ0 tm @ m @r a @r U ==> gEQ0 tm U.
Proof.
  intros tm m a U. unfold gEQ0.
  pose proof (dqP_ok U) as D. pose proof (qP_ok (dqT U)) as Q0.
  pose proof (extQ4_1_ok tm (E0 (dqT U))) as E.
  pose proof (chkHF_ok tableT4 Lf (extT4 tm (E0 (dqT U)))) as K.
  change (chkHt tableT4 Lf (extT4 tm (E0 (dqT U)))) with (chkH Lf (extT4 tm (E0 (dqT U)))) in K.
  pose proof (equal_bt U (qT (dqT U))) as E1. sp2 E1.
  destruct (chkH Lf (extT4 tm (E0 (dqT U)))) as [|u0|xa ya] eqn:ER.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geQ0, E0 in *; run.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geQ0, E0 in *; run.
  - pose proof (qP_ok (Fk xa ya)) as Q.
    destruct (combination_eq_dec U _); cbn [bt] in *; unfold geQ0, E0 in *; run.
Qed.

Definition geQ1 (tm : Combination) : Combination :=
  Eval cbv -[equal extQ4_1 chkHF qP dqP get_r get_l get_s pf4_nm tableT4] in
  to_tree (star "n" (star "a" (star "U"
   ((star "x" (star "r"
      ((star "H"
         ((star "R"
            (Val equal @@ Ref "U"
               @@ ((Val qP @@ (Val dqP @@ Ref "x")) ''* BigStep.updates.lab (fk (Val pf4_nm) (Ref "r")))
              @@ (case3 (Ref "R") (Val Lf) "u" (Val Lf) "xa" "ya"
                    (sm (BigStep.updates.lab (fk (Val pf4_nm) (Val qP @@ Ref "R")))))
              @@ Val Lf))
          @@ (Val chkHF @@ fk (Val tableT4) (fk (Ref "H")
                (Val extQ4_1 @@ fk (Val tm) (fk (Val dqP @@ Ref "x") (Ref "H")))))))
       @@ fk (Val dqP @@ Ref "r") (Val Lf))))
    @@ r85.P1t (Ref "U") @@ R3 (r85.P2t (Ref "U")))))).

Definition gEQ1 (tm U : Combination) : Combination :=
  let X := dqT (r85.P1 U) in let r := R3c (r85.P2 U) in
  let R := chkH (L1 (dqT r)) (extT4 tm (E1 X (dqT r))) in
  if combination_eq_dec U (qT X '* 'label[Fk pf4_nm r]) then
    match R with Fk _ _ => Sm ('label[Fk pf4_nm (qT R)]) | _ => Lf end
  else Lf.

Lemma geQ1_ok : forall tm m a U, geQ1 tm @ m @r a @r U ==> gEQ1 tm U.
Proof.
  intros tm m a U. unfold gEQ1, R3c, r85.P1, r85.P2.
  pose proof (get_l_spec U) as A1. pose proof (get_s_spec (Lo U)) as A2.
  pose proof (get_r_spec (St (Lo U))) as A3. pose proof (get_r_spec (Ro (St (Lo U)))) as A4.
  pose proof (get_r_spec U) as B1. pose proof (get_r_spec (Ro U)) as B2.
  set (W := Ro (Ro U)) in *.
  pose proof (get_r_spec W) as B3. pose proof (get_r_spec (Ro W)) as B4. pose proof (get_r_spec (Ro (Ro W))) as B5.
  set (x := Ro (Ro (St (Lo U)))) in *. set (r := Ro (Ro (Ro W))) in *.
  pose proof (dqP_ok x) as DX. pose proof (qP_ok (dqT x)) as QX. pose proof (dqP_ok r) as D.
  set (H := L1 (dqT r)).
  pose proof (extQ4_1_ok tm (E1 (dqT x) (dqT r))) as E.
  pose proof (chkHF_ok tableT4 H (extT4 tm (E1 (dqT x) (dqT r)))) as K.
  change (chkHt tableT4 H (extT4 tm (E1 (dqT x) (dqT r)))) with (chkH H (extT4 tm (E1 (dqT x) (dqT r)))) in K.
  pose proof (equal_bt U (qT (dqT x) '* 'label[Fk pf4_nm r])) as E1'. sp2 E1'.
  destruct (chkH H (extT4 tm (E1 (dqT x) (dqT r)))) as [|u0|xa ya] eqn:ER.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geQ1, H, E1, L1 in *; run.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geQ1, H, E1, L1 in *; run.
  - pose proof (qP_ok (Fk xa ya)) as Q.
    destruct (combination_eq_dec U _); cbn [bt] in *; unfold geQ1, H, E1, L1 in *; run.
Qed.

Definition geQ2 (tm : Combination) : Combination :=
  Eval cbv -[equal extQ4_1 chkHF qP dqP get_r get_l get_s pf4_nm tableT4] in
  to_tree (star "n" (star "a" (star "U"
   ((star "x" (star "r1" (star "r2"
      ((star "H"
         ((star "R"
            (Val equal @@ Ref "U"
               @@ ((Val qP @@ (Val dqP @@ Ref "x"))
                    ''* (BigStep.updates.lab (fk (Val pf4_nm) (Ref "r1")) ''* BigStep.updates.lab (fk (Val pf4_nm) (Ref "r2"))))
              @@ (case3 (Ref "R") (Val Lf) "u" (Val Lf) "xa" "ya"
                    (sm (BigStep.updates.lab (fk (Val pf4_nm) (Val qP @@ Ref "R")))))
              @@ Val Lf))
          @@ (Val chkHF @@ fk (Val tableT4) (fk (Ref "H")
                (Val extQ4_1 @@ fk (Val tm) (fk (Val dqP @@ Ref "x") (Ref "H")))))))
       @@ fk (Val dqP @@ Ref "r1") (fk (Val dqP @@ Ref "r2") (Val Lf))))))
    @@ r85.P1t (Ref "U") @@ R3 (r85.P1t (r85.P2t (Ref "U"))) @@ R3 (r85.P2t (r85.P2t (Ref "U"))))))).

Definition gEQ2 (tm U : Combination) : Combination :=
  let X := dqT (r85.P1 U) in let r1 := R3c (r85.P1 (r85.P2 U)) in let r2 := R3c (r85.P2 (r85.P2 U)) in
  let R := chkH (L2 (dqT r1) (dqT r2)) (extT4 tm (E2 X (dqT r1) (dqT r2))) in
  if combination_eq_dec U (qT X '* ('label[Fk pf4_nm r1] '* 'label[Fk pf4_nm r2])) then
    match R with Fk _ _ => Sm ('label[Fk pf4_nm (qT R)]) | _ => Lf end
  else Lf.

Lemma geQ2_ok : forall tm m a U, geQ2 tm @ m @r a @r U ==> gEQ2 tm U.
Proof.
  intros tm m a U. unfold gEQ2, R3c, r85.P1, r85.P2.
  pose proof (get_l_spec U) as A1. pose proof (get_s_spec (Lo U)) as A2.
  pose proof (get_r_spec (St (Lo U))) as A3. pose proof (get_r_spec (Ro (St (Lo U)))) as A4.
  pose proof (get_r_spec U) as B1. pose proof (get_r_spec (Ro U)) as B2.
  set (W := Ro (Ro U)) in *.
  pose proof (get_l_spec W) as C1. pose proof (get_s_spec (Lo W)) as C2.
  pose proof (get_r_spec (St (Lo W))) as C3. pose proof (get_r_spec (Ro (St (Lo W)))) as C4.
  set (W1 := Ro (Ro (St (Lo W)))) in *.
  pose proof (get_r_spec W1) as C5. pose proof (get_r_spec (Ro W1)) as C6. pose proof (get_r_spec (Ro (Ro W1))) as C7.
  pose proof (get_r_spec W) as B3. pose proof (get_r_spec (Ro W)) as B4.
  set (W2 := Ro (Ro W)) in *.
  pose proof (get_r_spec W2) as B5. pose proof (get_r_spec (Ro W2)) as B6. pose proof (get_r_spec (Ro (Ro W2))) as B7.
  set (x := Ro (Ro (St (Lo U)))) in *. set (r1 := Ro (Ro (Ro W1))) in *. set (r2 := Ro (Ro (Ro W2))) in *.
  pose proof (dqP_ok x) as DX. pose proof (qP_ok (dqT x)) as QX.
  pose proof (dqP_ok r1) as D1. pose proof (dqP_ok r2) as D2.
  set (H := L2 (dqT r1) (dqT r2)).
  pose proof (extQ4_1_ok tm (E2 (dqT x) (dqT r1) (dqT r2))) as E.
  pose proof (chkHF_ok tableT4 H (extT4 tm (E2 (dqT x) (dqT r1) (dqT r2)))) as K.
  change (chkHt tableT4 H (extT4 tm (E2 (dqT x) (dqT r1) (dqT r2))))
    with (chkH H (extT4 tm (E2 (dqT x) (dqT r1) (dqT r2)))) in K.
  pose proof (equal_bt U (qT (dqT x) '* ('label[Fk pf4_nm r1] '* 'label[Fk pf4_nm r2]))) as E1'. sp2 E1'.
  destruct (chkH H (extT4 tm (E2 (dqT x) (dqT r1) (dqT r2)))) as [|u0|xa ya] eqn:ER.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geQ2, H, E2, L2 in *; run.
  - destruct (combination_eq_dec U _); cbn [bt] in *; unfold geQ2, H, E2, L2 in *; run.
  - pose proof (qP_ok (Fk xa ya)) as Q.
    destruct (combination_eq_dec U _); cbn [bt] in *; unfold geQ2, H, E2, L2 in *; run.
Qed.

Definition D_Q0 (tm : Combination) : Combination := guard1 (CQ0 tm) '* geQ0 tm.
Definition D_Q1 (tm : Combination) : Combination := guard1 (CQ1 tm) '* geQ1 tm.
Definition D_Q2 (tm : Combination) : Combination := guard1 (CQ2 tm) '* geQ2 tm.

(** ** Soundness, once for every template *)
Section PfQ.
Variable O : Combination.
Hypothesis HO : forall r D, O @ Fk pf4_nm r @r tp O ==> Sm D -> D = D_Pf4 r.
Hypothesis HA : forall r, O @ Fk pf4_nm r @r tp O ==> Sm (D_Pf4 r).
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

Lemma quote_forces : forall v X, v : qT X -> v = qT X.
Proof. intros v X H. exact (concrete_type_forces O _ _ (qT_concrete X) H). Qed.

Theorem gQ0_decl_sound : forall tm nm, decl_sound O nm (D_Q0 tm).
Proof using HO HA.
  intros tm nm k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec (CQ0 tm) C)) as E.
  destruct (combination_eq_dec (CQ0 tm) C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O) in Hc; [subst c|apply CQ0_concrete].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (geQ0_ok _ _ _ U)) as EU.
  unfold gEQ0 in EU. cbv zeta in EU. set (X := dqT U) in *.
  destruct (combination_eq_dec U _) as [HU|]; [|discriminate].
  destruct (chkH Lf (extT4 tm (E0 X))) as [|u|x0 y0] eqn:ER; [discriminate|discriminate|].
  injection EU as EV. subst V. rewrite HU in Hv. apply quote_forces in Hv. subst v.
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (Ct_eval _ _ _ _ (gQ0_eval tm X))) as ->.
  rewrite ER.
  apply (tmpl_result O HA Lf Lf Lf); [| | |exact ER|reflexivity].
  - intros i. rewrite nthP_Lf. apply infer_leaf.
  - intros i. left. apply nthP_Lf.
  - intros i. rewrite !nthP_Lf. reflexivity.
Qed.

Theorem gQ1_decl_sound : forall tm nm, decl_sound O nm (D_Q1 tm).
Proof using HO HA.
  intros tm nm k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec (CQ1 tm) C)) as E.
  destruct (combination_eq_dec (CQ1 tm) C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O) in Hc; [subst c|apply CQ1_concrete].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (geQ1_ok _ _ _ U)) as EU.
  unfold gEQ1 in EU. cbv zeta in EU. set (X := dqT (r85.P1 U)) in *. set (r := R3c (r85.P2 U)) in *.
  destruct (combination_eq_dec U _) as [HU|]; [|discriminate].
  destruct (chkH (L1 (dqT r)) (extT4 tm (E1 X (dqT r)))) as [|u|x0 y0] eqn:ER; [discriminate|discriminate|].
  injection EU as EV. subst V. rewrite HU in Hv.
  destruct (pair_type_inv O v _ _ Hv) as [v0 [v1 [-> [Hv0 Hv1]]]].
  apply quote_forces in Hv0. subst v0.
  destruct (pf4_inv_K1 O HO v1 r Hv1) as [x [X1 [-> [Hx [Hf Hr]]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (Ct_eval _ _ _ _ (gQ1_eval tm X x r))) as ->.
  rewrite ER.
  rewrite <- Hr in Hf. destruct (chkS4_fork_cert X1 Hf) as [a [b [c ->]]].
  apply (tmpl_result O HA (Fk x Lf) (Fk (Fk (Fk a b) c) Lf) (L1 (dqT r))); [| | |exact ER|reflexivity].
  - intros i. destruct i as [|j|]; cbn [nthP Lo Ro]; [exact Hx|rewrite !nthP_Lf; apply infer_leaf|apply infer_leaf].
  - intros i. destruct (nthP_one i (Fk (Fk a b) c)) as [->| ->]; [right; eauto|left; reflexivity].
  - intros i. destruct i as [|j|]; cbn [nthP Lo Ro]; [exact Hr|rewrite !nthP_Lf; reflexivity|reflexivity].
Qed.

Theorem gQ2_decl_sound : forall tm nm, decl_sound O nm (D_Q2 tm).
Proof using HO HA.
  intros tm nm k C U V c v w HC HE Hc Hv _ Hw.
  destruct (BigStep.typing.app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ HC' _ (guard1_spec (CQ2 tm) C)) as E.
  destruct (combination_eq_dec (CQ2 tm) C) as [<-|]; [|discriminate].
  apply (concrete_type_forces O) in Hc; [subst c|apply CQ2_concrete].
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (geQ2_ok _ _ _ U)) as EU.
  unfold gEQ2 in EU. cbv zeta in EU. set (X := dqT (r85.P1 U)) in *.
  set (r1 := R3c (r85.P1 (r85.P2 U))) in *. set (r2 := R3c (r85.P2 (r85.P2 U))) in *.
  destruct (combination_eq_dec U _) as [HU|]; [|discriminate].
  destruct (chkH (L2 (dqT r1) (dqT r2)) (extT4 tm (E2 X (dqT r1) (dqT r2)))) as [|u|x0 y0] eqn:ER;
    [discriminate|discriminate|].
  injection EU as EV. subst V. rewrite HU in Hv.
  destruct (pair_type_inv O v _ _ Hv) as [v0 [v' [-> [Hv0 Hv']]]].
  apply quote_forces in Hv0. subst v0.
  destruct (pair_type_inv O v' _ _ Hv') as [v1 [v2 [-> [Hv1 Hv2]]]].
  destruct (pf4_inv_K1 O HO v1 r1 Hv1) as [x1 [X1 [-> [Hx1 [Hf1 Hr1]]]]].
  destruct (pf4_inv_K1 O HO v2 r2 Hv2) as [x2 [X2 [-> [Hx2 [Hf2 Hr2]]]]].
  apply evaln_eval in Hw.
  pose proof (eval_deterministic _ _ Hw _ (Ct_eval _ _ _ _ (gQ2_eval tm X x1 r1 x2 r2))) as ->.
  rewrite ER.
  rewrite <- Hr1 in Hf1. destruct (chkS4_fork_cert X1 Hf1) as [a1 [b1 [c1 ->]]].
  rewrite <- Hr2 in Hf2. destruct (chkS4_fork_cert X2 Hf2) as [a2 [b2 [c2 ->]]].
  apply (tmpl_result O HA (Fk x1 (Fk x2 Lf)) (Fk (Fk (Fk a1 b1) c1) (Fk (Fk (Fk a2 b2) c2) Lf)) (L2 (dqT r1) (dqT r2)));
    [| | |exact ER|reflexivity].
  - intros i. destruct i as [|[|j|]|]; cbn [nthP Lo Ro]; [exact Hx1|exact Hx2|rewrite !nthP_Lf; apply infer_leaf
      |apply infer_leaf|apply infer_leaf].
  - intros i. destruct (nthP_two i (Fk (Fk a1 b1) c1) (Fk (Fk a2 b2) c2)) as [->|[->| ->]];
      [right; eauto|right; eauto|left; reflexivity].
  - intros i. destruct i as [|[|j|]|]; cbn [nthP Lo Ro];
      [exact Hr1|exact Hr2|rewrite !nthP_Lf; reflexivity|reflexivity|reflexivity].
Qed.
End PfQ.

(** ** The type is exactly the checker's verdict *)
Lemma gEQ0_at : forall tm X, gEQ0 tm (qT X) =
  match chkH Lf (extT4 tm (E0 X)) with Fk a b => Sm (Pf4 (Fk a b)) | _ => Lf end.
Proof.
  intros tm X. unfold gEQ0. rewrite dqT_qT.
  destruct (combination_eq_dec _ _) as [_|n0]; [|contradiction n0; reflexivity].
  destruct (chkH _ _); reflexivity.
Qed.
Lemma gEQ1_at : forall tm X J1, gEQ1 tm (qT X '* Pf4 J1) =
  match chkH (L1 J1) (extT4 tm (E1 X J1)) with Fk a b => Sm (Pf4 (Fk a b)) | _ => Lf end.
Proof.
  intros tm X J1. unfold gEQ1, R3c, r85.P1, r85.P2, Pf4, pf4_name. cbn [Lo Ro St]. rewrite !dqT_qT.
  destruct (combination_eq_dec _ _) as [_|n0]; [|contradiction n0; reflexivity].
  destruct (chkH _ _); reflexivity.
Qed.
Lemma gEQ2_at : forall tm X J1 J2, gEQ2 tm (qT X '* (Pf4 J1 '* Pf4 J2)) =
  match chkH (L2 J1 J2) (extT4 tm (E2 X J1 J2)) with Fk a b => Sm (Pf4 (Fk a b)) | _ => Lf end.
Proof.
  intros tm X J1 J2. unfold gEQ2, R3c, r85.P1, r85.P2, Pf4, pf4_name. cbn [Lo Ro St]. rewrite !dqT_qT.
  destruct (combination_eq_dec _ _) as [_|n0]; [|contradiction n0; reflexivity].
  destruct (chkH _ _); reflexivity.
Qed.

Definition verdict (R : Combination) : Combination := match R with Fk a b => Sm (Pf4 (Fk a b)) | _ => Lf end.

Section QTypes.
Variable O : Combination.

Theorem gQ0_type : forall tm nm X, O @ nm @r tp O ==> Sm (D_Q0 tm) ->
  tp O @ 'label[nm] @r qT X ==> verdict (chkH Lf (extT4 tm (E0 X))).
Proof.
  intros tm nm X Hrow. eapply tp_abs; [exact Hrow|]. apply elim_of_fwd.
  pose proof (geQ0_ok tm nm (tp O) (qT X)) as E. rewrite gEQ0_at in E. exact E.
Qed.
Theorem gQ1_type : forall tm nm X J1, O @ nm @r tp O ==> Sm (D_Q1 tm) ->
  tp O @ 'label[nm] @r (qT X '* Pf4 J1) ==> verdict (chkH (L1 J1) (extT4 tm (E1 X J1))).
Proof.
  intros tm nm X J1 Hrow. eapply tp_abs; [exact Hrow|]. apply elim_of_fwd.
  pose proof (geQ1_ok tm nm (tp O) (qT X '* Pf4 J1)) as E. rewrite gEQ1_at in E. exact E.
Qed.
Theorem gQ2_type : forall tm nm X J1 J2, O @ nm @r tp O ==> Sm (D_Q2 tm) ->
  tp O @ 'label[nm] @r (qT X '* (Pf4 J1 '* Pf4 J2)) ==> verdict (chkH (L2 J1 J2) (extT4 tm (E2 X J1 J2))).
Proof.
  intros tm nm X J1 J2 Hrow. eapply tp_abs; [exact Hrow|]. apply elim_of_fwd.
  pose proof (geQ2_ok tm nm (tp O) (qT X '* (Pf4 J1 '* Pf4 J2))) as E. rewrite gEQ2_at in E. exact E.
Qed.
End QTypes.

Lemma tagged_eval_CQ0 : forall tm nm X, 'tagged[CQ0 tm, nm] @ qT X
  ==> 'tagged['K1 (subQ Lf (extT4 tm (E0 X))), Fk pf4_nm (qT (chkH Lf (extT4 tm (E0 X))))].
Proof. intros. apply tagged_eval, Ct_eval, gQ0_eval. Qed.
Lemma tagged_eval_CQ1 : forall tm nm X x r, 'tagged[CQ1 tm, nm] @ (qT X '* 'tagged['K1 x, Fk pf4_nm r])
  ==> 'tagged['K1 (subQ (Fk x Lf) (extT4 tm (E1 X (dqT r)))),
               Fk pf4_nm (qT (chkH (L1 (dqT r)) (extT4 tm (E1 X (dqT r)))))].
Proof. intros. apply tagged_eval, Ct_eval, gQ1_eval. Qed.
Lemma tagged_eval_CQ2 : forall tm nm X x1 r1 x2 r2,
  'tagged[CQ2 tm, nm] @ (qT X '* ('tagged['K1 x1, Fk pf4_nm r1] '* 'tagged['K1 x2, Fk pf4_nm r2]))
  ==> 'tagged['K1 (subQ (Fk x1 (Fk x2 Lf)) (extT4 tm (E2 X (dqT r1) (dqT r2)))),
               Fk pf4_nm (qT (chkH (L2 (dqT r1) (dqT r2)) (extT4 tm (E2 X (dqT r1) (dqT r2)))))].
Proof. intros. apply tagged_eval, Ct_eval, gQ2_eval. Qed.

From Stdlib Require Import NArith.
Eval vm_compute in [r99.nsize gQ0; r99.nsize gQ1; r99.nsize gQ2].

Definition r115_results := (gQ0_concrete, gQ1_concrete, gQ2_concrete, CQ0_concrete, CQ1_concrete, CQ2_concrete,
  gQ0_eval, gQ1_eval, gQ2_eval, geQ0_ok, geQ1_ok, geQ2_ok, gQ0_decl_sound, gQ1_decl_sound, gQ2_decl_sound,
  gQ0_type, gQ1_type, gQ2_type, tagged_eval_CQ0, tagged_eval_CQ1, tagged_eval_CQ2).
Print Assumptions r115_results.
