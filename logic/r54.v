(** * r54 (2026-12-03): the checker of r53 (with the case split) as a tree
    program chkP4, proved to compute [chk4] and [chks4] at every tree. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing.
From Reflect Require Import r28 r42 r43 r45 r46 r48 r49 r51 r53.
Open Scope string_scope.

(** replP @ Fk Lf (Fk c t) = replT c t;  replP @ Fk (Sm Lf) (Fk c T) = replTs c T *)
Definition repl_body : Combination := Eval cbv -[equal] in to_tree
  (star "rec" (star "p" (case3 (Ref "p") none "u" none "fl" "X"
    (case3 (Ref "X") none "u" none "c" "t"
      (case3 (Ref "fl")
        (IFb (op equal @@ Ref "t" @@ Ref "c") (Val Lf)
           (case3 (Ref "t") (Ref "t") "u" (Ref "t") "a" "b"
              (case3 (Ref "a") (Ref "t") "u" (Ref "t") "H" "T"
                 (case3 (Ref "b") (fk (fk (Ref "H") (Ref "rec" @@ fk (sm (Val Lf)) (fk (Ref "c") (Ref "T")))) (Val Lf))
                    "u" (Ref "t") "x" "y" (Ref "t")))))
        "u" (case3 (Ref "t") (Ref "t") "u" (Ref "t") "a" "T2"
               (fk (Ref "rec" @@ fk (Val Lf) (fk (Ref "c") (Ref "a"))) (Ref "rec" @@ fk (sm (Val Lf)) (fk (Ref "c") (Ref "T2")))))
        "x" "y" none))))).
Definition replP : Combination := Z repl_body.
Lemma replP_ok_n : forall n t, csz t <= n -> forall c,
  replP @ Fk Lf (Fk c t) ==> replT c t /\ replP @ Fk (Sm Lf) (Fk c t) ==> replTs c t.
Proof.
  induction n as [|n IH]; intros t Hs c; [destruct t; cbn in Hs; lia|].
  split; destruct t as [|u|a b]; cbn [replT replTs];
  [destruct (ceqT Lf c) eqn:V|destruct (ceqT (Sm u) c) eqn:V|destruct (ceqT (Fk a b) c) eqn:V|..];
  repeat match goal with |- context [match ?x with _ => _ end] => is_var x; destruct x end;
  repeat match goal with
  | V : ceqT ?a ?b = true |- _ => pose proof (equal_eval a); pose proof (equal1_eq a); apply ceqT_true in V; subst
  | V : ceqT ?a ?b = false |- _ => apply ceqT_false in V; pose proof (equal_eval a); pose proof (equal1_neq a b V); clear V
  end;
  try (match goal with |- context [replTs c ?T] => pose proof (IH T ltac:(cbn [csz] in Hs; lia) c) as [? ?] end);
  try (match goal with |- context [replT c ?T] => pose proof (IH T ltac:(cbn [csz] in Hs; lia) c) as [? ?] end);
  unfold replP; apply Z_unfold; fold replP; unfold repl_body;
  evaluate2; repeat first [eassumption | progress evaluate2].
Qed.
Lemma replP_ok1 : forall c t, replP @ Fk Lf (Fk c t) ==> replT c t.
Proof. intros c t. exact (proj1 (replP_ok_n _ t (le_n _) c)). Qed.
Lemma replP_ok2 : forall c T, replP @ Fk (Sm Lf) (Fk c T) ==> replTs c T.
Proof. intros c T. exact (proj2 (replP_ok_n _ T (le_n _) c)). Qed.

Definition chk4_term : Term :=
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
       "t9" (case3 (Ref "t9")
       (* 9 cases *)
       (case3 (Ref "P") none "u" none "CC" "AB"
        (case3 (Ref "CC") none "u" none "C0" "C1"
         (case3 (Ref "AB") none "u" none "A" "B"
          (case3 (Ref "A") none "u" none "A1" "A2"
           (case3 (Ref "A2")
            (case3 (Ref "A1") none "u" none "Hd" "T"
             (case3 (Ref "Hd") none "u" none "GH" "W"
              (case3 (Ref "W") none "w"
               (case3 (Ref "GH") none "u" none "G" "H"
                (case3 (Ref "T") none "u" none "c" "ps"
                 (case3 (rcall2 (Val Lf) (Ref "C0")) none "u" none "S0" "N"
                  (case3 (Ref "N") (case3 (rcall2 (Val Lf) (Ref "C1")) none "u" none "s1" "s2"
                 (IFe (Ref "S0") (fk (cpTt (Ref "G") (Val replP @@ fk (sm (Val Lf)) (fk (Ref "c") (Ref "ps")))) (Val replP @@ fk (Val Lf) (fk (Ref "c") (Ref "B"))))
                   (IFe (fk (Ref "s1") (Ref "s2")) (fk (fk (cpTt (Ref "H") (fk (cpTt (Val predT) (fk (Ref "c") (Val Lf))) (fk (cpTt (Ref "Hd") (fk (cpTt (Val predT) (fk (Ref "c") (Val Lf))) (Ref "ps"))) (Ref "ps")))) (Ref "B")) (Ref "N"))
                     (fk (fk (Ref "A") (Ref "B")) (Ref "N"))))) "u" (case3 (rcall2 (Val Lf) (Ref "C1")) none "u" none "s1" "s2"
                 (IFe (Ref "S0") (fk (cpTt (Ref "G") (Val replP @@ fk (sm (Val Lf)) (fk (Ref "c") (Ref "ps")))) (Val replP @@ fk (Val Lf) (fk (Ref "c") (Ref "B"))))
                   (IFe (fk (Ref "s1") (Ref "s2")) (fk (fk (cpTt (Ref "H") (fk (cpTt (Val predT) (fk (Ref "c") (Val Lf))) (fk (cpTt (Ref "Hd") (fk (cpTt (Val predT) (fk (Ref "c") (Val Lf))) (Ref "ps"))) (Ref "ps")))) (Ref "B")) (Ref "N"))
                     (fk (fk (Ref "A") (Ref "B")) (Ref "N"))))) "x" "y" none))))
               "x" "y" none)))
            "u" none "x" "y" none)))))
       "u" none "x" "y" none)
       "x" "y" none)
       "x" "y" none)
       "x" "y" none) "x" "y" none) "x" "y" none) "x" "y" none) "x" "y" none) "x" "y" none) "x" "y" none))
    (* chks4 *)
    "u" (case3 (Ref "X") none "u" none "Cs" "N"
          (case3 (Ref "Cs") (fk (Val Lf) (Val Lf)) "u" none "C1" "Cs1"
             (case3 (rcall2 (Val Lf) (Ref "C1")) none "u" none "AB" "N1"
                (case3 (Ref "AB") none "u" none "A" "B"
                   (case3 (rcall2 (sm (Val Lf)) (fk (Ref "Cs1") (Ref "N"))) none "u" none "T" "T2"
                      (IFe (Ref "N1") (Ref "N") (fk (fk (Ref "A") (Ref "T")) (fk (Ref "B") (Ref "T2")))))))))
    "x" "y" none))).
Definition chk4_body : Combination := Eval cbv -[lawP equal indP prsP lenP replP] in to_tree chk4_term.
Definition chkP4 : Combination := Z chk4_body.

Example t4_1 : run (chkP4 @ Fk Lf c_leadd) = Some (optS (chk4 c_leadd)). Proof. vm_compute. reflexivity. Qed.
Example t4_2 : run (chkP4 @ Fk Lf c_split) = Some (optS (chk4 c_split)). Proof. vm_compute. reflexivity. Qed.
Example t4_3 : run (chkP4 @ Fk Lf (cCases (joinC A1 Lf N3) (joinC A1 Lf N3) (impT c0 qb) Lf)) = Some Lf. Proof. vm_compute. reflexivity. Qed.

Lemma chk4_fk : forall C S, chk4 C = Some S -> exists a b, S = Fk a b.
Proof.
  intros C S H; destruct C; cbn in H; try discriminate;
  repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
  try discriminate; injection H as <-; eauto.
Qed.

Lemma chkP4_ok_n : forall n C, csz C <= n ->
  chkP4 @ Fk Lf C ==> optS (chk4 C) /\ forall N, chkP4 @ Fk (Sm Lf) (Fk C N) ==> optS (chks4 C N).
Proof.
  induction n as [|n IH]; intros C Hs; [destruct C; cbn in Hs; lia|].
  split; [|intros N0]; destruct C as [|C0|C1 C2]; cbn [chk4 chks4];
  repeat match goal with
  | |- context [match ?x with _ => _ end] => is_var x; destruct x
  | |- context [chk4 ?D] => let V := fresh "V" in destruct (chk4 D) eqn:V
  | |- context [chks4 ?D ?M] => let V := fresh "V" in destruct (chks4 D M) eqn:V
  | |- context [lawT ?A] => let V := fresh "V" in destruct (lawT A) eqn:V
  | |- context [indTs ?t] => let V := fresh "V" in destruct (indTs t) eqn:V
  | |- context [ceqT ?a ?b] => let V := fresh "V" in destruct (ceqT a b) eqn:V
  | |- context [lenT ?a ?b] => let V := fresh "V" in destruct (lenT a b) eqn:V
  end;
  cbn [andb optS] in *;
  repeat match goal with
  | V : chk4 ?D = Some ?S |- _ => is_var S; let a := fresh "s" in let b := fresh "s" in destruct (chk4_fk _ _ V) as (a & b & ->)
  end;
  repeat match goal with
  | V : chk4 ?D = ?r |- _ =>
      let K := fresh "K" in pose proof (proj1 (IH D ltac:(cbn [csz] in Hs; lia))) as K; rewrite V in K; cbn [optS] in K; clear V
  | V : chks4 ?D ?M = ?r |- _ =>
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
  unfold chkP4; apply Z_unfold; fold chkP4; unfold chk4_body;
  evaluate2; repeat first [eassumption | apply prsP_ok | apply replP_ok1 | apply replP_ok2 | progress evaluate2].
Qed.

Theorem chkP4_ok : forall C, chkP4 @ Fk Lf C ==> optS (chk4 C).
Proof. intros C. exact (proj1 (chkP4_ok_n (csz C) C (le_n _))). Qed.

(** What the tree checker returns, other than a leaf, is a true statement. *)
Theorem chkP4_sound : forall C S, chkP4 @ Fk Lf C ==> S -> S <> Lf ->
  exists A B N, S = Fk (Fk A B) N /\ holdsN N A B.
Proof.
  intros C S E Nl. pose proof (eval_deterministic _ _ E _ (chkP4_ok C)) as ->.
  destruct (chk4 C) as [S'|] eqn:Ec; [|cbn in Nl; contradiction].
  cbn [optS]. destruct (proj1 (chk4_sound_n (csz C) C (le_n _)) _ Ec) as [A [B [N [K U]]]].
  subst S'. exists A, B, N. split; [reflexivity|exact U].
Qed.
Print Assumptions chkP4_sound.
