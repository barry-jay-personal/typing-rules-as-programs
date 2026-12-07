(** * r76 (2026-12-04): the boolean checker of r73 as a tree program chkBP,
    proved to compute [chkB] and [chksB] at every tree (r62's pattern, with
    rule 11, the boolean case, and r75's helpers). *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing.
From Reflect Require Import r28 r42 r43 r45 r46 r48 r49 r51 r53 r54 r57 r59 r60 r61 r62 r73 r74 r75.
Open Scope string_scope.

Definition chkB_term : Term :=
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
          (case3 (Val lawLBP @@ Ref "A") none "B" (fk (fk (Ref "A") (Ref "B")) (Ref "N")) "x" "y" none))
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
            (case3 (rcall2 (Val Lf) (Ref "Cb")) none "u" none "x0" "Sg"
             (case3 (Ref "Sg") none "SL0" (case3 (Ref "SL0") none "u" none "tg0" "L" (case3 (Ref "tg0") (case3 (rcall2 (Val Lf) (Ref "Cs")) none "u" none "s1" "s2" (IFb (Val indBP @@ fk (sm (Val Lf)) (Ref "ps")) (IFe (fk (Ref "x0") (Ref "Sg")) (fk (fk (cpTt (Ref "f") (fk (Val Lf) (Val prsLP @@ fk (Val (tg 1)) (Ref "L")))) (cpTt (Ref "G") (Ref "ps"))) (sm (fk (Val Lf) (Ref "L")))) (IFe (fk (Ref "s1") (Ref "s2")) (fk (fk (cpTt (Ref "f") (fk (cpTt (Val (Sm Lf)) (fk P0t (Val Lf))) (Val prsLP @@ fk (Val (tg 1)) (Ref "L")))) (cpTt (Ref "H") (fk P0t (fk (Ref "f") (Ref "ps"))))) (sm (fk (Val Lf) (Ref "L")))) (fk (fk (Ref "f") (cpTt (fk (fk (Ref "G") (Ref "H")) (sm (Val Lf))) (fk P0t (Ref "ps")))) (Ref "Sg")))) none)) "u" none "x" "y" none)) "x" "y" none)))))))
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
                   (case3 (Ref "N") (case3 (Ref "M") (IFb (Val instOKBP @@ fk (Ref "T") (fk (Ref "N") (Ref "M"))) (fk (fk (cpTt (Ref "A") (Ref "T")) (cpTt (Ref "B") (Ref "T"))) (Ref "M")) none) "u" (IFb (Val instOKBP @@ fk (Ref "T") (fk (Ref "N") (Ref "M"))) (fk (fk (cpTt (Ref "A") (Ref "T")) (cpTt (Ref "B") (Ref "T"))) (Ref "M")) none) "x" "y" none) "u" (case3 (Ref "M") (IFb (Val instOKBP @@ fk (Ref "T") (fk (Ref "N") (Ref "M"))) (fk (fk (cpTt (Ref "A") (Ref "T")) (cpTt (Ref "B") (Ref "T"))) (Ref "M")) none) "u" (IFb (Val instOKBP @@ fk (Ref "T") (fk (Ref "N") (Ref "M"))) (fk (fk (cpTt (Ref "A") (Ref "T")) (cpTt (Ref "B") (Ref "T"))) (Ref "M")) none) "x" "y" none) "x" "y" none)))))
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
                 (IFb (Val numcBP @@ fk (Ref "c") (Ref "N")) (IFe (Ref "S0") (fk (cpTt (Ref "G") (Val replP @@ fk (sm (Val Lf)) (fk (Ref "c") (Ref "ps")))) (Val replP @@ fk (Val Lf) (fk (Ref "c") (Ref "B"))))
                   (IFe (fk (Ref "s1") (Ref "s2")) (fk (fk (cpTt (Ref "H") (fk (cpTt (Val predT) (fk (Ref "c") (Val Lf))) (fk (cpTt (Ref "Hd") (fk (cpTt (Val predT) (fk (Ref "c") (Val Lf))) (Ref "ps"))) (Ref "ps")))) (Ref "B")) (Ref "N"))
                     (fk (fk (Ref "A") (Ref "B")) (Ref "N")))) none)) "u" (case3 (rcall2 (Val Lf) (Ref "C1")) none "u" none "s1" "s2"
                 (IFb (Val numcBP @@ fk (Ref "c") (Ref "N")) (IFe (Ref "S0") (fk (cpTt (Ref "G") (Val replP @@ fk (sm (Val Lf)) (fk (Ref "c") (Ref "ps")))) (Val replP @@ fk (Val Lf) (fk (Ref "c") (Ref "B"))))
                   (IFe (fk (Ref "s1") (Ref "s2")) (fk (fk (cpTt (Ref "H") (fk (cpTt (Val predT) (fk (Ref "c") (Val Lf))) (fk (cpTt (Ref "Hd") (fk (cpTt (Val predT) (fk (Ref "c") (Val Lf))) (Ref "ps"))) (Ref "ps")))) (Ref "B")) (Ref "N"))
                     (fk (fk (Ref "A") (Ref "B")) (Ref "N")))) none)) "x" "y" none))))
               "x" "y" none)))
            "u" none "x" "y" none)))))
       "t10" (case3 (Ref "t10")
       (* 10 list induction *)
       (case3 (Ref "P") none "u" none "CC" "FGHp"
        (case3 (Ref "CC") none "u" none "Cb" "Cs"
         (case3 (Ref "FGHp") none "u" none "f" "GHp"
          (case3 (Ref "GHp") none "u" none "G" "Hp"
           (case3 (Ref "Hp") none "u" none "H" "ps"
            (case3 (rcall2 (Val Lf) (Ref "Cb")) none "u" none "x0" "Sg"
             (case3 (Ref "Sg") none "SL0" (case3 (Ref "SL0") none "u" none "tg0" "L" (case3 (Ref "tg0") none "u" (case3 (rcall2 (Val Lf) (Ref "Cs")) none "u" none "s1" "s2" (IFb (Val indBP @@ fk (sm (Val Lf)) (Ref "ps")) (IFe (fk (Ref "x0") (Ref "Sg")) (fk (fk (cpTt (Ref "f") (fk (Val nilT) (Val prsLP @@ fk (Val (tg 1)) (Ref "L")))) (cpTt (Ref "G") (Ref "ps"))) (sm (fk (sm (Val Lf)) (Ref "L")))) (IFe (fk (Ref "s1") (Ref "s2")) (fk (fk (cpTt (Ref "f") (fk (cpTt (Val consT) (fk P0t (fk (Val Pr1) (Val Lf)))) (Val prsLP @@ fk (Val (tg 2)) (Ref "L")))) (cpTt (Ref "H") (fk P0t (fk (Val Pr1) (fk (cpTt (Ref "f") (fk (Val Pr1) (Val prsLP @@ fk (Val (tg 2)) (Ref "L")))) (Val mapcpP @@ fk (Ref "ps") (fk (Val Pr1) (Val prsLP @@ fk (Val (tg 2)) (Ref "L"))))))))) (sm (fk (Val Lf) (fk (sm (Val Lf)) (Ref "L"))))) (fk (fk (Ref "f") (cpTt (fk (fk (Ref "G") (Ref "H")) (fk (Val Lf) (Val Lf))) (fk P0t (Ref "ps")))) (Ref "Sg")))) none)) "x" "y" none)) "x" "y" none)))))))
       "t11" (case3 (Ref "t11")
       (* 11 boolean case *)
       (case3 (Ref "P") none "u" none "CC" "FGHp"
        (case3 (Ref "CC") none "u" none "Cb" "Cs"
         (case3 (Ref "FGHp") none "u" none "f" "GHp"
          (case3 (Ref "GHp") none "u" none "G" "Hp"
           (case3 (Ref "Hp") none "u" none "H" "ps"
            (case3 (rcall2 (Val Lf) (Ref "Cb")) none "u" none "x0" "Sg"
             (case3 (Ref "Sg") none "SL0" (case3 (Ref "SL0") none "u" none "tg0" "L" (case3 (Ref "tg0") none "u" none "x" "y"
               (case3 (rcall2 (Val Lf) (Ref "Cs")) none "u" none "s1" "s2"
                 (IFe (fk (Ref "x0") (Ref "Sg"))
                      (fk (fk (cpTt (Ref "f") (fk (Val ttT) (Val prsLP @@ fk (Val (tg 1)) (Ref "L")))) (cpTt (Ref "G") (Ref "ps"))) (sm (fk (Val (Fk Lf Lf)) (Ref "L"))))
                  (IFe (fk (Ref "s1") (Ref "s2"))
                      (fk (fk (cpTt (Ref "f") (fk (Val ffT) (Val prsLP @@ fk (Val (tg 1)) (Ref "L")))) (cpTt (Ref "H") (Ref "ps"))) (sm (fk (Val (Fk Lf Lf)) (Ref "L"))))
                    (fk (fk (Ref "f") (cpTt (fk (sm (fk (Ref "G") (Ref "H"))) (Val Lf)) (fk P0t (Ref "ps")))) (Ref "Sg")))))))
              "x" "y" none)))))))
       "u" none "x" "y" none)
       "x" "y" none)
       "x" "y" none)
       "x" "y" none)
       "x" "y" none)
       "x" "y" none) "x" "y" none) "x" "y" none) "x" "y" none) "x" "y" none) "x" "y" none) "x" "y" none))
    (* chksB *)
    "u" (case3 (Ref "X") none "u" none "Cs" "N"
          (case3 (Ref "Cs") (fk (Val Lf) (Val Lf)) "u" none "C1" "Cs1"
             (case3 (rcall2 (Val Lf) (Ref "C1")) none "u" none "AB" "N1"
                (case3 (Ref "AB") none "u" none "A" "B"
                   (case3 (rcall2 (sm (Val Lf)) (fk (Ref "Cs1") (Ref "N"))) none "u" none "T" "T2"
                      (IFe (Ref "N1") (Ref "N") (fk (fk (Ref "A") (Ref "T")) (fk (Ref "B") (Ref "T2")))))))))
    "x" "y" none))).
Definition chkB_body : Combination := Eval cbv -[lawLBP equal indBP prsLP instOKBP replP numcBP mapcpP] in to_tree chkB_term.
Definition chkBP : Combination := Z chkB_body.

Example tB_1 : run (chkBP @ Fk Lf s_andtt) = Some (optS (chkB s_andtt)). Proof. vm_compute. reflexivity. Qed.
Example tB_2 : run (chkBP @ Fk Lf s_notnot) = Some (optS (chkB s_notnot)). Proof. vm_compute. reflexivity. Qed.
Example tB_3 : run (chkBP @ Fk Lf s_itexx) = Some (optS (chkB s_itexx)). Proof. vm_compute. reflexivity. Qed.
Example tB_4 : run (chkBP @ Fk Lf s_demorgan) = Some (optS (chkB s_demorgan)). Proof. vm_compute. reflexivity. Qed.

Lemma chkB_fk : forall C S, chkB C = Some S -> exists a b, S = Fk a b.
Proof.
  intros C S H; destruct C; cbn in H; try discriminate;
  repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
  try discriminate; injection H as <-; eauto.
Qed.

Lemma chkBP_ok_n : forall n C, csz C <= n ->
  chkBP @ Fk Lf C ==> optS (chkB C) /\ forall N, chkBP @ Fk (Sm Lf) (Fk C N) ==> optS (chksB C N).
Proof.
  induction n as [|n IH]; intros C Hs; [destruct C; cbn in Hs; lia|].
  split; [|intros N0]; destruct C as [|C0|C1 C2]; cbn [chkB chksB];
  repeat match goal with
  | |- context [match ?x with _ => _ end] => is_var x; destruct x
  | |- context [chkB ?D] => let V := fresh "V" in destruct (chkB D) eqn:V
  | |- context [chksB ?D ?M] => let V := fresh "V" in destruct (chksB D M) eqn:V
  | |- context [lawLB ?A] => let V := fresh "V" in destruct (lawLB A) eqn:V
  | |- context [indBTs ?t] => let V := fresh "V" in destruct (indBTs t) eqn:V
  | |- context [ceqT ?a ?b] => let V := fresh "V" in destruct (ceqT a b) eqn:V
  | |- context [instOKB ?a ?b ?c] => let V := fresh "V" in destruct (instOKB a b c) eqn:V
  | |- context [numcB ?a ?b] => let V := fresh "V" in destruct (numcB a b) eqn:V
  end;
  cbn [andb optS] in *;
  repeat match goal with
  | V : chkB ?D = Some ?S |- _ => is_var S; let a := fresh "s" in let b := fresh "s" in destruct (chkB_fk _ _ V) as (a & b & ->)
  end;
  repeat match goal with
  | V : chkB ?D = ?r |- _ =>
      let K := fresh "K" in pose proof (proj1 (IH D ltac:(cbn [csz] in Hs; lia))) as K; rewrite V in K; cbn [optS] in K; clear V
  | V : chksB ?D ?M = ?r |- _ =>
      let K := fresh "K" in pose proof (proj2 (IH D ltac:(cbn [csz] in Hs; lia)) M) as K; rewrite V in K; cbn [optS] in K; clear V
  | V : lawLB ?A = ?r |- _ =>
      let K := fresh "K" in pose proof (lawLBP_ok A) as K; rewrite V in K; cbn [optL] in K; clear V
  | V : indBTs ?t = ?b |- _ =>
      let K := fresh "K" in pose proof (indBP_ok t) as K; rewrite V in K; cbn [bT] in K; clear V
  | V : instOKB ?a ?b ?c = ?r |- _ =>
      let K := fresh "K" in pose proof (instOKBP_ok a b c) as K; rewrite V in K; cbn [bT] in K; clear V
  | V : numcB ?a ?b = ?r |- _ =>
      let K := fresh "K" in pose proof (numcBP_ok a b) as K; rewrite V in K; cbn [bT] in K; clear V
  | V : ceqT ?a ?b = true |- _ => pose proof (equal_eval a); pose proof (equal1_eq a); apply ceqT_true in V; unfold baseN, stepN, baseL, stepL, bcaseT, bcaseF in V; first [injection V as; subst | subst]
  | V : ceqT ?a ?b = false |- _ => apply ceqT_false in V; pose proof (equal_eval a); pose proof (equal1_neq a b V); clear V
  end;
  unfold chkBP; apply Z_unfold; fold chkBP; unfold chkB_body;
  evaluate2; repeat first [eassumption | apply prsLP_ok | apply replP_ok1 | apply replP_ok2 | apply mapcpP_ok | progress evaluate2].
Qed.

Theorem chkBP_ok : forall C, chkBP @ Fk Lf C ==> optS (chkB C).
Proof. intros C. exact (proj1 (chkBP_ok_n (csz C) C (le_n _))). Qed.

(** What the tree checker returns, other than a leaf, is a statement that holds. *)
Theorem chkBP_sound : forall C S, chkBP @ Fk Lf C ==> S -> S <> Lf ->
  exists A B N, S = Fk (Fk A B) N /\ holdsB N A B.
Proof.
  intros C S E Nl. pose proof (eval_deterministic _ _ E _ (chkBP_ok C)) as ->.
  destruct (chkB C) as [S'|] eqn:Ec; [|cbn in Nl; contradiction].
  cbn [optS]. destruct (proj1 (chkB_sound_n (csz C) C (le_n _)) _ Ec) as [A [B [N [K U]]]].
  subst S'. exists A, B, N. split; [reflexivity|exact U].
Qed.
Definition r76_results := (chkBP_ok, chkBP_sound).
Print Assumptions r76_results.
