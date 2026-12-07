(** * r49 (2026-12-03): the checker of r48 (with the instance rule) as a
    tree program chkP3, proved to compute [chk3] and [chks3] at every tree. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing.
From Reflect Require Import r28 r42 r43 r45 r46 r48.
Open Scope string_scope.

(** lenP @ Fk T N = bT (lenT T N) *)
Definition len_body : Combination := Eval cbv in to_tree
  (star "rec" (star "p" (case3 (Ref "p") none "u" none "T" "N"
     (case3 (Ref "T") (case3 (Ref "N") (Val 'K) "u" (Val 'KI) "x" "y" (Val 'KI))
        "u" (Val 'KI)
        "t" "T2" (case3 (Ref "N") (Val 'KI) "N2" (Ref "rec" @@ fk (Ref "T2") (Ref "N2")) "x" "y" (Val 'KI)))))).
Definition lenP : Combination := Z len_body.
Lemma lenP_ok : forall T N, lenP @ Fk T N ==> bT (lenT T N).
Proof.
  induction T as [|u _|t _ T2 IH]; intros [|N2|x y]; cbn [lenT bT]; unfold lenP; apply Z_unfold; unfold len_body;
  evaluate2; repeat first [fold lenP; apply IH | progress evaluate2].
Qed.

Definition chk3_term : Term :=
  star "rec" (star "p" (case3 (Ref "p") none "u" none "fl" "X"
  (case3 (Ref "fl")
    (case3 (Ref "X") none "u" none "tag" "P"
     (case3 (Ref "tag")
       (* 0 refl *)
       (case3 (Ref "P") none "u" none "A" "N" (fk (fk (Ref "A") (Ref "A")) (Ref "N")))
       "t1" (case3 (Ref "t1")
       (* 1 sym *)
       (case3 (rcall2 (Val Lf) (Ref "P")) none "u" none "AB" "N"
          (case3 (Ref "AB") none "u" none "A" "B" (fk (fk (Ref "B") (Ref "A")) (Ref "N"))))
       "t2" (case3 (Ref "t2")
       (* 2 law *)
       (case3 (Ref "P") none "u" none "A" "N"
          (case3 (Val lawP @@ Ref "A") none "B" (fk (fk (Ref "A") (Ref "B")) (Ref "N")) "x" "y" none))
       "t3" (case3 (Ref "t3")
       (* 3 trans *)
       (case3 (Ref "P") none "u" none "C1" "C2"
          (case3 (rcall2 (Val Lf) (Ref "C1")) none "u" none "AB" "N"
             (case3 (Ref "AB") none "u" none "A" "B"
                (case3 (rcall2 (Val Lf) (Ref "C2")) none "u" none "BD" "N2"
                   (case3 (Ref "BD") none "u" none "B2" "D"
                      (IFe (fk (Ref "B") (Ref "N")) (fk (Ref "B2") (Ref "N2")) (fk (fk (Ref "A") (Ref "D")) (Ref "N"))))))))
       "t4" (case3 (Ref "t4")
       (* 4 congT *)
       (case3 (Ref "P") none "u" none "H" "CN"
          (case3 (Ref "CN") none "u" none "Cs" "N"
             (case3 (rcall2 (sm (Val Lf)) (fk (Ref "Cs") (Ref "N"))) none "u" none "T" "T2"
                (fk (fk (cpTt (Ref "H") (Ref "T")) (cpTt (Ref "H") (Ref "T2"))) (Ref "N")))))
       "t5" (case3 (Ref "t5")
       (* 5 congH *)
       (case3 (Ref "P") none "u" none "C1" "T"
          (case3 (rcall2 (Val Lf) (Ref "C1")) none "u" none "HH" "N"
             (case3 (Ref "HH") none "u" none "H" "H2"
                (case3 (Ref "N") none "u" none "x" "y"
                   (fk (fk (cpTt (Ref "H") (Ref "T")) (cpTt (Ref "H2") (Ref "T"))) (Ref "N"))))))
       "t6" (case3 (Ref "t6")
       (* 6 ind *)
       (case3 (Ref "P") none "u" none "CC" "FGHp"
        (case3 (Ref "CC") none "u" none "Cb" "Cs"
         (case3 (Ref "FGHp") none "u" none "f" "GHp"
          (case3 (Ref "GHp") none "u" none "G" "Hp"
           (case3 (Ref "Hp") none "u" none "H" "ps"
            (case3 (rcall2 (Val Lf) (Ref "Cb")) none "u" none "x0" "SN"
             (case3 (Ref "SN") none
               "K" (case3 (rcall2 (Val Lf) (Ref "Cs")) none "u" none "s1" "s2"
                     (IFb (Val indP @@ fk (sm (Val Lf)) (Ref "ps"))
                        (IFe (fk (Ref "x0") (sm (Ref "K")))
                             (fk (fk (cpTt (Ref "f") (fk (Val Lf) (Val prsP @@ fk (Val (Sm Lf)) (Ref "K")))) (cpTt (Ref "G") (Ref "ps"))) (sm (Ref "K")))
                             (IFe (fk (Ref "s1") (Ref "s2"))
                                  (fk (fk (cpTt (Ref "f") (fk (cpTt (Val (Sm Lf)) (fk P0t (Val Lf))) (Val prsP @@ fk (Val (Sm Lf)) (Ref "K"))))
                                          (cpTt (Ref "H") (fk P0t (fk (Ref "f") (Ref "ps"))))) (sm (Ref "K")))
                                  (fk (fk (Ref "f") (cpTt (fk (fk (Ref "G") (Ref "H")) (sm (Val Lf))) (fk P0t (Ref "ps")))) (sm (Ref "K")))))
                        none))
               "x" "y" none)))))))
       "t7" (case3 (Ref "t7")
       (* 7 weaken *)
       (case3 (Ref "P") none "u" none "C1" "N2"
          (case3 (rcall2 (Val Lf) (Ref "C1")) none "u" none "AB" "N"
             (case3 (Ref "AB") none "u" none "A" "B"
                (case3 (Ref "N") none "u" none "x" "y" (fk (fk (Ref "A") (Ref "B")) (Ref "N2"))))))
       "t8" (case3 (Ref "t8")
       (* 8 instance *)
       (case3 (Ref "P") none "u" none "C1" "TM"
          (case3 (Ref "TM") none "u" none "T" "M"
             (case3 (rcall2 (Val Lf) (Ref "C1")) none "u" none "AB" "N"
                (case3 (Ref "AB") none "u" none "A" "B"
                   (case3 (Ref "N") (case3 (Ref "M") (IFb (Val lenP @@ fk (Ref "T") (Ref "N")) (fk (fk (cpTt (Ref "A") (Ref "T")) (cpTt (Ref "B") (Ref "T"))) (Ref "M")) none) "u" (IFb (Val lenP @@ fk (Ref "T") (Ref "N")) (fk (fk (cpTt (Ref "A") (Ref "T")) (cpTt (Ref "B") (Ref "T"))) (Ref "M")) none) "x" "y" none) "u" (case3 (Ref "M") (IFb (Val lenP @@ fk (Ref "T") (Ref "N")) (fk (fk (cpTt (Ref "A") (Ref "T")) (cpTt (Ref "B") (Ref "T"))) (Ref "M")) none) "u" (IFb (Val lenP @@ fk (Ref "T") (Ref "N")) (fk (fk (cpTt (Ref "A") (Ref "T")) (cpTt (Ref "B") (Ref "T"))) (Ref "M")) none) "x" "y" none) "x" "y" none)))))
       "u" none "x" "y" none)
       "x" "y" none)
       "x" "y" none) "x" "y" none) "x" "y" none) "x" "y" none) "x" "y" none) "x" "y" none) "x" "y" none))
    (* chks3 *)
    "u" (case3 (Ref "X") none "u" none "Cs" "N"
          (case3 (Ref "Cs") (fk (Val Lf) (Val Lf)) "u" none "C1" "Cs1"
             (case3 (rcall2 (Val Lf) (Ref "C1")) none "u" none "AB" "N1"
                (case3 (Ref "AB") none "u" none "A" "B"
                   (case3 (rcall2 (sm (Val Lf)) (fk (Ref "Cs1") (Ref "N"))) none "u" none "T" "T2"
                      (IFe (Ref "N1") (Ref "N") (fk (fk (Ref "A") (Ref "T")) (fk (Ref "B") (Ref "T2")))))))))
    "x" "y" none))).
Definition chk3_body : Combination := Eval cbv -[lawP equal indP prsP lenP] in to_tree chk3_term.
Definition chkP3 : Combination := Z chk3_body.

Example t3_1 : run (chkP3 @ Fk Lf c_comm) = Some (optS (chk3 c_comm)). Proof. vm_compute. reflexivity. Qed.
Example t3_2 : run (chkP3 @ Fk Lf c_plusS) = Some (optS (chk3 c_plusS)). Proof. vm_compute. reflexivity. Qed.
Example t3_3 : run (chkP3 @ Fk Lf (cInst c_xplus0 ps1 Lf)) = Some (optS (chk3 (cInst c_xplus0 ps1 Lf))). Proof. vm_compute. reflexivity. Qed.
Example t3_4 : run (chkP3 @ Fk Lf (cInst c_xplus0 Lf N2)) = Some Lf. Proof. vm_compute. reflexivity. Qed.
Example t3_5 : run (chkP3 @ Fk Lf (cInst c_xplus0 ps1 NA)) = Some Lf. Proof. vm_compute. reflexivity. Qed.

Lemma chk3_fk : forall C S, chk3 C = Some S -> exists a b, S = Fk a b.
Proof.
  intros C S H; destruct C; cbn in H; try discriminate;
  repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
  try discriminate; injection H as <-; eauto.
Qed.

Lemma chkP3_ok_n : forall n C, csz C <= n ->
  chkP3 @ Fk Lf C ==> optS (chk3 C) /\ forall N, chkP3 @ Fk (Sm Lf) (Fk C N) ==> optS (chks3 C N).
Proof.
  induction n as [|n IH]; intros C Hs; [destruct C; cbn in Hs; lia|].
  split; [|intros N0]; destruct C as [|C0|C1 C2]; cbn [chk3 chks3];
  repeat match goal with
  | |- context [match ?x with _ => _ end] => is_var x; destruct x
  | |- context [chk3 ?D] => let V := fresh "V" in destruct (chk3 D) eqn:V
  | |- context [chks3 ?D ?M] => let V := fresh "V" in destruct (chks3 D M) eqn:V
  | |- context [lawT ?A] => let V := fresh "V" in destruct (lawT A) eqn:V
  | |- context [indTs ?t] => let V := fresh "V" in destruct (indTs t) eqn:V
  | |- context [ceqT ?a ?b] => let V := fresh "V" in destruct (ceqT a b) eqn:V
  | |- context [lenT ?a ?b] => let V := fresh "V" in destruct (lenT a b) eqn:V
  end;
  cbn [andb optS] in *;
  repeat match goal with
  | V : chk3 ?D = Some ?S |- _ => is_var S; let a := fresh "s" in let b := fresh "s" in destruct (chk3_fk _ _ V) as (a & b & ->)
  end;
  repeat match goal with
  | V : chk3 ?D = ?r |- _ =>
      let K := fresh "K" in pose proof (proj1 (IH D ltac:(cbn [csz] in Hs; lia))) as K; rewrite V in K; cbn [optS] in K; clear V
  | V : chks3 ?D ?M = ?r |- _ =>
      let K := fresh "K" in pose proof (proj2 (IH D ltac:(cbn [csz] in Hs; lia)) M) as K; rewrite V in K; cbn [optS] in K; clear V
  | V : lawT ?A = ?r |- _ =>
      let K := fresh "K" in pose proof (lawP_ok A) as K; rewrite V in K; cbn [optL] in K; clear V
  | V : indTs ?t = ?b |- _ =>
      let K := fresh "K" in pose proof (proj2 (indP_ok_n _ t (le_n _))) as K; rewrite V in K; cbn [bT] in K; clear V
  | V : lenT ?a ?b = ?r |- _ =>
      let K := fresh "K" in pose proof (lenP_ok a b) as K; rewrite V in K; cbn [bT] in K; clear V
  | V : ceqT ?a ?b = true |- _ => pose proof (equal_eval a); pose proof (equal1_eq a); apply ceqT_true in V; unfold baseS, stepS in V; first [injection V as; subst | subst]
  | V : ceqT ?a ?b = false |- _ => apply ceqT_false in V; pose proof (equal_eval a); pose proof (equal1_neq a b V); clear V
  end;
  unfold chkP3; apply Z_unfold; fold chkP3; unfold chk3_body;
  evaluate2; repeat first [eassumption | apply prsP_ok | progress evaluate2].
Qed.

Theorem chkP3_ok : forall C, chkP3 @ Fk Lf C ==> optS (chk3 C).
Proof. intros C. exact (proj1 (chkP3_ok_n (csz C) C (le_n _))). Qed.

(** What the tree checker returns, other than a leaf, is a true statement. *)
Theorem chkP3_sound : forall C S, chkP3 @ Fk Lf C ==> S -> S <> Lf ->
  exists A B N, S = Fk (Fk A B) N /\ holdsN N A B.
Proof.
  intros C S E Nl. pose proof (eval_deterministic _ _ E _ (chkP3_ok C)) as ->.
  destruct (chk3 C) as [S'|] eqn:Ec; [|cbn in Nl; contradiction].
  cbn [optS]. destruct (proj1 (chk3_sound_n (csz C) C (le_n _)) _ Ec) as [A [B [N [K U]]]].
  subst S'. exists A, B, N. split; [reflexivity|exact U].
Qed.
Print Assumptions chkP3_sound.
