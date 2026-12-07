(** * r46 (2026-12-03): the checker of r45 as tree programs, proved to compute
    [chk2] and [chks2] at every tree. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing.
From Reflect Require Import r28 r42 r43 r45.
Open Scope string_scope.

(** A lazy conditional on K / KI, as r24's IF. *)
Definition IFb (c a b : Term) : Term := let vs := uniq (fv a ++ fv b) in refs (c @@ stars vs a @@ stars vs b) vs.
Definition bT (b : bool) : Combination := if b then 'K else 'KI.

(** prsP @ Fk i K = prsTt i K *)
Definition prs_body : Combination := Eval cbv in to_tree
  (star "rec" (star "p" (case3 (Ref "p") none "u" none "i" "K"
     (case3 (Ref "K") none "K2" (fk (sm (sm (Ref "i"))) (Ref "rec" @@ fk (sm (Ref "i")) (Ref "K2"))) "x" "y" none)))).
Definition prsP : Combination := Z prs_body.
Lemma prsP_ok : forall K i, prsP @ Fk i K ==> prsTt i K.
Proof.
  induction K as [|K2 IH|a _ b _]; intros i; unfold prsP; apply Z_unfold; unfold prs_body; cbn [prsTt];
  evaluate2; repeat first [fold prsP; apply IH | progress evaluate2].
Qed.

(** indP @ Fk Lf t = bT (indT t), indP @ Fk (Sm Lf) t = bT (indTs t) *)
Definition ind_body : Combination := Eval cbv in to_tree
  (star "rec" (star "p" (case3 (Ref "p") none "u" none "fl" "t"
    (case3 (Ref "fl")
       (case3 (Ref "t") (Val 'K)
          "u" (case3 (Ref "u") (Val 'KI) "n" (case3 (Ref "n") (Val 'KI) "m" (Val 'K) "x" "y" (Val 'KI)) "x" "y" (Val 'K))
          "a" "b" (case3 (Ref "a") (Val 'K) "u" (Val 'K) "H" "T"
                     (case3 (Ref "b") (Ref "rec" @@ fk (sm (Val Lf)) (Ref "T")) "u" (Val 'KI) "x" "y" (Val 'K))))
       "u" (case3 (Ref "t") (Val 'K) "u" (Val 'K) "a" "T"
              (IFb (Ref "rec" @@ fk (Val Lf) (Ref "a")) (Ref "rec" @@ fk (sm (Val Lf)) (Ref "T")) (Val 'KI)))
       "x" "y" none)))).
Definition indP : Combination := Z ind_body.

Lemma indP_ok_n : forall n t, csz t <= n -> indP @ Fk Lf t ==> bT (indT t) /\ indP @ Fk (Sm Lf) t ==> bT (indTs t).
Proof.
  induction n as [|n IH]; intros t Hs; [destruct t; cbn in Hs; lia|].
  split; destruct t as [|u|a b]; cbn [indT indTs];
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
  repeat match goal with
  | |- context [indTs ?T] => is_var T; let K := fresh "K" in pose proof (proj2 (IH T ltac:(cbn [csz] in Hs; lia))) as K;
       destruct (indTs T); revert K
  | |- context [indT ?T] => is_var T; let K := fresh "K" in pose proof (proj1 (IH T ltac:(cbn [csz] in Hs; lia))) as K;
       destruct (indT T); revert K
  end; intros;
  cbn [bT andb] in *; unfold indP; apply Z_unfold; fold indP; unfold ind_body;
  evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

(** chkP2 @ Fk Lf C = optS (chk2 C);  chkP2 @ Fk (Sm Lf) (Fk Cs N) = optS (chks2 Cs N) *)
Definition cpTt (H T : Term) : Term := fk (fk H T) (Val Lf).
Definition rcall2 (fl x : Term) : Term := Ref "rec" @@ fk fl x.
Definition LETt (x : string) (e b : Term) : Term := star x b @@ e.
Definition IFe (a b th : Term) : Term := IFb (op equal @@ a @@ b) th none.
Definition P0t : Term := Val (Sm (Sm Lf)).

Definition chk2_term : Term :=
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
       "u" none "x" "y" none)
       "x" "y" none) "x" "y" none) "x" "y" none) "x" "y" none) "x" "y" none) "x" "y" none) "x" "y" none))
    (* chks2 *)
    "u" (case3 (Ref "X") none "u" none "Cs" "N"
          (case3 (Ref "Cs") (fk (Val Lf) (Val Lf)) "u" none "C1" "Cs1"
             (case3 (rcall2 (Val Lf) (Ref "C1")) none "u" none "AB" "N1"
                (case3 (Ref "AB") none "u" none "A" "B"
                   (case3 (rcall2 (sm (Val Lf)) (fk (Ref "Cs1") (Ref "N"))) none "u" none "T" "T2"
                      (IFe (Ref "N1") (Ref "N") (fk (fk (Ref "A") (Ref "T")) (fk (Ref "B") (Ref "T2")))))))))
    "x" "y" none))).
Definition chk2_body : Combination := Eval cbv -[lawP equal indP prsP] in to_tree chk2_term.
Definition chkP2 : Combination := Z chk2_body.

Example t2_1 : run (chkP2 @ Fk Lf c_xplus0) = Some (optS (chk2 c_xplus0)). Proof. vm_compute. reflexivity. Qed.
Example t2_2 : run (chkP2 @ Fk Lf c_step) = Some (optS (chk2 c_step)). Proof. vm_compute. reflexivity. Qed.
Example t2_3 : run (chkP2 @ Fk Lf (cSym c_step)) = Some (optS (chk2 (cSym c_step))). Proof. vm_compute. reflexivity. Qed.
Example t2_4 : run (chkP2 @ Fk Lf (cInd c_step c_base P0 P0 Hs psZ)) = Some (optS (chk2 (cInd c_step c_base P0 P0 Hs psZ))). Proof. vm_compute. reflexivity. Qed.

Lemma chk2_fk : forall C S, chk2 C = Some S -> exists a b, S = Fk a b.
Proof.
  intros C S H; destruct C; cbn in H; try discriminate;
  repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
  try discriminate; injection H as <-; eauto.
Qed.

Lemma chkP2_ok_n : forall n C, csz C <= n ->
  chkP2 @ Fk Lf C ==> optS (chk2 C) /\ forall N, chkP2 @ Fk (Sm Lf) (Fk C N) ==> optS (chks2 C N).
Proof.
  induction n as [|n IH]; intros C Hs; [destruct C; cbn in Hs; lia|].
  split; [|intros N0]; destruct C as [|C0|C1 C2]; cbn [chk2 chks2];
  repeat match goal with
  | |- context [match ?x with _ => _ end] => is_var x; destruct x
  | |- context [chk2 ?D] => let V := fresh "V" in destruct (chk2 D) eqn:V
  | |- context [chks2 ?D ?M] => let V := fresh "V" in destruct (chks2 D M) eqn:V
  | |- context [lawT ?A] => let V := fresh "V" in destruct (lawT A) eqn:V
  | |- context [indTs ?t] => let V := fresh "V" in destruct (indTs t) eqn:V
  | |- context [ceqT ?a ?b] => let V := fresh "V" in destruct (ceqT a b) eqn:V
  end;
  cbn [andb optS] in *;
  repeat match goal with
  | V : chk2 ?D = Some ?S |- _ => is_var S; let a := fresh "s" in let b := fresh "s" in destruct (chk2_fk _ _ V) as (a & b & ->)
  end;
  repeat match goal with
  | V : chk2 ?D = ?r |- _ =>
      let K := fresh "K" in pose proof (proj1 (IH D ltac:(cbn [csz] in Hs; lia))) as K; rewrite V in K; cbn [optS] in K; clear V
  | V : chks2 ?D ?M = ?r |- _ =>
      let K := fresh "K" in pose proof (proj2 (IH D ltac:(cbn [csz] in Hs; lia)) M) as K; rewrite V in K; cbn [optS] in K; clear V
  | V : lawT ?A = ?r |- _ =>
      let K := fresh "K" in pose proof (lawP_ok A) as K; rewrite V in K; cbn [optL] in K; clear V
  | V : indTs ?t = ?b |- _ =>
      let K := fresh "K" in pose proof (proj2 (indP_ok_n _ t (le_n _))) as K; rewrite V in K; cbn [bT] in K; clear V
  | V : ceqT ?a ?b = true |- _ => pose proof (equal_eval a); pose proof (equal1_eq a); apply ceqT_true in V; unfold baseS, stepS in V; first [injection V as; subst | subst]
  | V : ceqT ?a ?b = false |- _ => apply ceqT_false in V; pose proof (equal_eval a); pose proof (equal1_neq a b V); clear V
  end;
  unfold chkP2; apply Z_unfold; fold chkP2; unfold chk2_body;
  evaluate2; repeat first [eassumption | apply prsP_ok | progress evaluate2].
Qed.

Theorem chkP2_ok : forall C, chkP2 @ Fk Lf C ==> optS (chk2 C).
Proof. intros C. exact (proj1 (chkP2_ok_n (csz C) C (le_n _))). Qed.

(** What the tree checker returns, other than a leaf, is a true statement. *)
Theorem chkP2_sound : forall C S, chkP2 @ Fk Lf C ==> S -> S <> Lf ->
  exists A B N, S = Fk (Fk A B) N /\ holdsN N A B.
Proof.
  intros C S E Nl. pose proof (eval_deterministic _ _ E _ (chkP2_ok C)) as ->.
  destruct (chk2 C) as [S'|] eqn:Ec; [|cbn in Nl; contradiction].
  cbn [optS]. destruct (proj1 (chk2_sound_n (csz C) C (le_n _)) _ Ec) as [A [B [N [K U]]]].
  subst S'. exists A, B, N. split; [reflexivity|exact U].
Qed.
Print Assumptions chkP2_sound.
