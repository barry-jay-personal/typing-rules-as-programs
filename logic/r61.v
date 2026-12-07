(** * r61 (2026-12-03): the list logic's checker (r59) as tree programs.
    Helpers first, each proved to compute its Rocq function at every input:
    lawLP (laws, with nil and list recursion), prsLP (projection lists over
    a signature), indLP (independence of the first argument), soP (sorts,
    over signatures given as tuples of tags), instOKP and numcP (the side
    conditions of the instance rule and of the case split). *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing.
From Reflect Require Import r28 r42 r43 r45 r46 r48 r49 r51 r53 r54 r57 r59 r60.
Open Scope string_scope.

Definition eqfacts : Prop := True.
Ltac pose_tag_equal :=
  pose proof (equal_eval Lf); pose proof (equal_eval (Sm Lf));
  pose proof (equal1_eq Lf); pose proof (equal1_eq (Sm Lf));
  pose proof (equal1_neq Lf (Sm Lf) ltac:(discriminate)); pose proof (equal1_neq (Sm Lf) Lf ltac:(discriminate)).

(** ** Laws *)
Definition lawNilP : Combination := Eval cbv in to_tree (star "A"
  (case3 (Ref "A") none "u" none "A1" "A2"
    (case3 (Ref "A2")
      (case3 (Ref "A1") none "u" none "Hd" "T"
        (case3 (Ref "Hd") none "u" none "h1" "h2"
           (case3 (Ref "h1") (case3 (Ref "h2") (sm (Val nilT)) "u" none "x" "y" none) "u" none "x" "y" none)))
      "u" none "x" "y" none))).
Lemma lawNilP_ok : forall A, lawNilP @ A ==> optL (lawNil A).
Proof.
  intros A. unfold lawNil.
  repeat match goal with |- context [match ?x with Lf => _ | Sm _ => _ | Fk _ _ => _ end] => destruct x end;
  cbn [optL]; unfold lawNilP; evaluate2; repeat progress evaluate2.
Qed.

Definition lawLstP : Combination := Eval cbv in to_tree (star "A"
  (case3 (Ref "A") none "u" none "A1" "A2"
    (case3 (Ref "A2")
      (case3 (Ref "A1") none "u" none "Hd" "T"
        (case3 (Ref "Hd") none "u" none "GH" "W"
          (case3 (Ref "W") none "u" none "x" "y"
            (case3 (Ref "GH") none "u" none "G" "H"
              (case3 (Ref "T") none "u" none "t" "R"
                (case3 (Ref "t")
                   (sm (cpTt (Ref "G") (Ref "R")))
                   "u" none
                   "t1" "t2"
                   (case3 (Ref "t1")
                      (case3 (Ref "t2") (sm (cpTt (Ref "G") (Ref "R"))) "u" none "x" "y" none)
                      "u" none
                      "c" "u"
                      (case3 (Ref "t2")
                         (case3 (Ref "c") none "u" none "c1" "c2"
                           (case3 (Ref "c1") none "c3"
                             (case3 (Ref "c3")
                               (case3 (Ref "c2")
                                 (case3 (Ref "u") none "z" none "a" "u2"
                                   (case3 (Ref "u2") none "z" none "b" "u3"
                                     (case3 (Ref "u3")
                                       (sm (cpTt (Ref "H") (fk (Ref "a") (fk (Ref "b") (fk (cpTt (Ref "Hd") (fk (Ref "b") (Ref "R"))) (Ref "R"))))))
                                       "z" none "x" "y" none)))
                                 "z" none "x" "y" none)
                               "z" none "x" "y" none)
                             "x" "y" none))
                         "z" none "x" "y" none))))))))
      "u" none "x" "y" none))).
Lemma lawLstP_ok : forall A, lawLstP @ A ==> optL (lawLst A).
Proof.
  intros A. unfold lawLst.
  repeat match goal with |- context [match ?x with Lf => _ | Sm _ => _ | Fk _ _ => _ end] => destruct x end;
  cbn [optL]; unfold lawLstP; evaluate2; repeat progress evaluate2.
Qed.

Definition lawLP : Combination := Eval cbv -[lawNilP lawP lawLstP] in to_tree (star "A"
  (case3 (Val lawNilP @@ Ref "A")
     (case3 (Val lawP @@ Ref "A") (Val lawLstP @@ Ref "A") "B" (sm (Ref "B")) "x" "y" none)
     "B" (sm (Ref "B")) "x" "y" none)).
Lemma lawLP_ok : forall A, lawLP @ A ==> optL (lawL A).
Proof.
  intros A. unfold lawL. pose proof (lawNilP_ok A) as K1. pose proof (lawP_ok A) as K2. pose proof (lawLstP_ok A) as K3.
  destruct (lawNil A) eqn:E1; destruct (lawT A) eqn:E2; cbn [optL] in *; unfold lawLP;
  evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

(** ** Projections over a signature: prsLP @ Fk i L = prsLt i L *)
Definition prsL_body : Combination := Eval cbv in to_tree
  (star "rec" (star "p" (case3 (Ref "p") none "u" none "i" "L"
     (case3 (Ref "L") none "u" none "t" "L2" (fk (sm (sm (Ref "i"))) (Ref "rec" @@ fk (sm (Ref "i")) (Ref "L2"))))))).
Definition prsLP : Combination := Z prsL_body.
Lemma prsLP_ok : forall L i, prsLP @ Fk i L ==> prsLt i L.
Proof.
  induction L as [|L2 IH|a _ b IH]; intros i; unfold prsLP; apply Z_unfold; unfold prsL_body; cbn [prsLt];
  evaluate2; repeat first [fold prsLP; apply IH | progress evaluate2].
Qed.

(** ** Independence of the first argument *)
Definition indL_body : Combination := Eval cbv in to_tree
  (star "rec" (star "p" (case3 (Ref "p") none "u" none "fl" "t"
    (case3 (Ref "fl")
       (case3 (Ref "t") (Val 'K)
          "u" (case3 (Ref "u") (Val 'KI) "n" (case3 (Ref "n") (Val 'KI) "m" (Val 'K) "x" "y" (Val 'KI)) "x" "y" (Val 'K))
          "a" "b" (case3 (Ref "a") (Val 'K)
                     "a1" (case3 (Ref "a1") (case3 (Ref "b") (Val 'KI) "u" (Val 'K) "x" "y" (Val 'K)) "u" (Val 'K) "x" "y" (Val 'K))
                     "H" "T"
                     (case3 (Ref "b") (Ref "rec" @@ fk (sm (Val Lf)) (Ref "T")) "u" (Val 'KI) "x" "y" (Val 'KI))))
       "u" (case3 (Ref "t") (Val 'K) "u" (Val 'K) "a" "T"
              (IFb (Ref "rec" @@ fk (Val Lf) (Ref "a")) (Ref "rec" @@ fk (sm (Val Lf)) (Ref "T")) (Val 'KI)))
       "x" "y" none)))).
Definition indLP : Combination := Z indL_body.
Lemma indLP_ok_n : forall n t, csz t <= n -> indLP @ Fk Lf t ==> bT (indLT t) /\ indLP @ Fk (Sm Lf) t ==> bT (indLTs t).
Proof.
  induction n as [|n IH]; intros t Hs; [destruct t; cbn in Hs; lia|].
  split; destruct t as [|u|a b]; cbn [indLT indLTs];
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
  repeat match goal with
  | |- context [indLTs ?T] => is_var T; let K := fresh "K" in pose proof (proj2 (IH T ltac:(cbn [csz] in Hs; lia))) as K;
       destruct (indLTs T); revert K
  | |- context [indLT ?T] => is_var T; let K := fresh "K" in pose proof (proj1 (IH T ltac:(cbn [csz] in Hs; lia))) as K;
       destruct (indLT T); revert K
  end; intros;
  cbn [bT andb] in *; unfold indLP; apply Z_unfold; fold indLP; unfold indL_body;
  evaluate2; repeat first [eassumption | progress evaluate2].
Qed.
Lemma indLP_ok : forall t, indLP @ Fk (Sm Lf) t ==> bT (indLTs t).
Proof. intros t. exact (proj2 (indLP_ok_n _ t (le_n _))). Qed.

(** ** Sorts: signatures as tuples of tags (number Lf, list Sm Lf) *)
Definition sigE (sig : list sort) : Combination := tupT (map tagT sig).
Definition encO (o : option sort) : Combination := match o with Some s => Sm (tagT s) | None => Lf end.
Definition encOs (o : option (list sort)) : Combination := match o with Some sg => Sm (sigE sg) | None => Lf end.

Definition nthO_body : Combination := Eval cbv in to_tree
  (star "rec" (star "p" (case3 (Ref "p") none "u" none "n" "S"
     (case3 (Ref "n")
        (case3 (Ref "S") none "u" none "s" "S2" (sm (Ref "s")))
        "m" (case3 (Ref "S") none "u" none "s" "S2" (Ref "rec" @@ fk (Ref "m") (Ref "S2")))
        "x" "y" (case3 (Ref "S") none "u" none "s" "S2" (sm (Ref "s"))))))).
Definition nthOP : Combination := Z nthO_body.
Lemma nthOP_ok : forall n sig, nthOP @ Fk n (sigE sig) ==> encO (nth_error sig (natOf n)).
Proof.
  induction n as [|m IH|a _ b _]; intros [|s sig]; cbn [natOf nth_error sigE tupT map encO];
  unfold nthOP; apply Z_unfold; unfold nthO_body; evaluate2;
  repeat first [fold nthOP; apply IH | progress evaluate2].
Qed.

Definition so_body : Combination := Eval cbv -[equal nthOP] in to_tree
  (star "rec" (star "p" (case3 (Ref "p") none "u" none "fl" "X"
    (case3 (Ref "X") none "u" none "S" "t"
      (case3 (Ref "fl")
        (* soT *)
        (case3 (Ref "t")
          (Val (Sm Lf))
          "u" (case3 (Ref "u")
                (case3 (Ref "S") none "z" none "s" "S2" (case3 (Ref "s") (Val (Sm Lf)) "z" none "x" "y" none))
                "n" (Val nthOP @@ fk (Ref "n") (Ref "S"))
                "x" "y" none)
          "a" "b" (case3 (Ref "a")
                (case3 (Ref "b") (Val (Sm (Sm Lf))) "z" none "x" "y" none)
                "a1" (case3 (Ref "a1")
                        (case3 (Ref "b")
                          (case3 (Ref "S") none "z" none "s0" "S1"
                            (case3 (Ref "s0")
                              (case3 (Ref "S1") none "z" none "s1" "S2"
                                (case3 (Ref "s1") none "z" (Val (Sm (Sm Lf))) "x" "y" none))
                              "z" none "x" "y" none))
                          "z" none "x" "y" none)
                        "z" none "x" "y" none)
                "H" "T"
                (case3 (Ref "b")
                  (case3 (Ref "rec" @@ fk (sm (Val Lf)) (fk (Ref "S") (Ref "T"))) none
                     "sg" (Ref "rec" @@ fk (Val Lf) (fk (Ref "sg") (Ref "H"))) "x" "y" none)
                  "w" (case3 (Ref "S") none "z" none "s0" "ps"
                        (case3 (Ref "s0")
                          (case3 (Ref "rec" @@ fk (Val Lf) (fk (Ref "ps") (Ref "H"))) none
                             "R" (case3 (Ref "rec" @@ fk (Val Lf) (fk (fk (Val Lf) (fk (Ref "R") (Ref "ps"))) (Ref "T"))) none
                                    "R2" (IFe (Ref "R") (Ref "R2") (sm (Ref "R"))) "x" "y" none)
                             "x" "y" none)
                          "z" none "x" "y" none))
                  "b1" "b2" (case3 (Ref "S") none "z" none "s0" "ps"
                        (case3 (Ref "s0") none
                          "z" (case3 (Ref "rec" @@ fk (Val Lf) (fk (Ref "ps") (Ref "H"))) none
                             "R" (case3 (Ref "rec" @@ fk (Val Lf) (fk (fk (Val Lf) (fk (sm (Val Lf)) (fk (Ref "R") (Ref "ps")))) (Ref "T"))) none
                                    "R2" (IFe (Ref "R") (Ref "R2") (sm (Ref "R"))) "x" "y" none)
                             "x" "y" none)
                          "x" "y" none)))))
        (* soTs *)
        "u" (case3 (Ref "t") (Val (Sm Lf)) "z" none "a" "T2"
              (case3 (Ref "rec" @@ fk (Val Lf) (fk (Ref "S") (Ref "a"))) none
                 "s" (case3 (Ref "rec" @@ fk (sm (Val Lf)) (fk (Ref "S") (Ref "T2"))) none
                        "sg" (sm (fk (Ref "s") (Ref "sg"))) "x" "y" none)
                 "x" "y" none))
        "x" "y" none))))).
Definition soP : Combination := Z so_body.

Example t_so1 : run (soP @ Fk Lf (Fk (sigE [SL; SL]) (rev1 (app2 P0 Pr1)))) = Some (encO (soT [SL; SL] (rev1 (app2 P0 Pr1)))).
Proof. vm_compute. reflexivity. Qed.
Example t_so2 : run (soP @ Fk Lf (Fk (sigE [SL; SL]) (len1 (app2 P0 Pr1)))) = Some (encO (soT [SL; SL] (len1 (app2 P0 Pr1)))).
Proof. vm_compute. reflexivity. Qed.

Lemma soP_ok_n : forall n t, csz t <= n -> forall sig,
  soP @ Fk Lf (Fk (sigE sig) t) ==> encO (soT sig t) /\ soP @ Fk (Sm Lf) (Fk (sigE sig) t) ==> encOs (soTs sig t).
Proof.
  induction n as [|n IH]; intros t Hs sig; [destruct t; cbn in Hs; lia|].
  split; destruct t as [|u|a b]; cbn [soT soTs];
  repeat match goal with
  | |- context [match ?x with _ => _ end] => is_var x; destruct x
  | |- context [soTs ?g ?u] => let V := fresh "V" in destruct (soTs g u) eqn:V
  | |- context [soT ?g ?u] => let V := fresh "V" in destruct (soT g u) eqn:V
  end;
  repeat match goal with
  | V : soT ?g ?u = ?r |- _ =>
      let K := fresh "K" in pose proof (proj1 (IH u ltac:(cbn [csz] in Hs; lia) g)) as K; rewrite V in K; clear V
  | V : soTs ?g ?u = ?r |- _ =>
      let K := fresh "K" in pose proof (proj2 (IH u ltac:(cbn [csz] in Hs; lia) g)) as K; rewrite V in K; clear V
  end;
  repeat match goal with s : sort |- _ => destruct s end;
  cbn [sigE tupT map tagT encO encOs sort_beq nth_error] in *;
  pose_tag_equal;
  unfold soP; apply Z_unfold; fold soP; unfold so_body;
  evaluate2; repeat first [eassumption | apply nthOP_ok | progress evaluate2].
Qed.
Lemma soP_ok1 : forall sig t, soP @ Fk Lf (Fk (sigE sig) t) ==> encO (soT sig t).
Proof. intros sig t. exact (proj1 (soP_ok_n _ t (le_n _) sig)). Qed.
Lemma soP_ok2 : forall sig t, soP @ Fk (Sm Lf) (Fk (sigE sig) t) ==> encOs (soTs sig t).
Proof. intros sig t. exact (proj2 (soP_ok_n _ t (le_n _) sig)). Qed.

(** canonP @ L = sigE (tagsOf L);  sigOfP @ M = sigE (sigOf M) *)
Definition canon_body : Combination := Eval cbv in to_tree
  (star "rec" (star "L" (case3 (Ref "L") (Val Lf) "u" (Val Lf) "t" "L2"
     (fk (case3 (Ref "t") (Val Lf) "u" (sm (Val Lf)) "x" "y" (sm (Val Lf))) (Ref "rec" @@ Ref "L2"))))).
Definition canonP : Combination := Z canon_body.
Lemma canonP_ok : forall L, canonP @ L ==> sigE (tagsOf L).
Proof.
  induction L as [|u _|t _ L2 IH]; cbn [tagsOf sigE map tupT]; unfold canonP; apply Z_unfold; unfold canon_body;
  [evaluate2|evaluate2|destruct t; cbn [tagT]; evaluate2; repeat first [fold canonP; apply IH | progress evaluate2]].
Qed.
Definition sigOfP : Combination := Eval cbv -[canonP] in to_tree (star "M"
  (case3 (Ref "M") (Val Lf) "L" (Val canonP @@ Ref "L") "x" "y" (Val Lf))).
Lemma sigOfP_ok : forall M, sigOfP @ M ==> sigE (sigOf M).
Proof.
  intros [|L|a b]; cbn [sigOf sigE map tupT]; unfold sigOfP; evaluate2;
  repeat first [apply canonP_ok | progress evaluate2].
Qed.

Lemma sigE_inj : forall a b, sigE a = sigE b -> a = b.
Proof. induction a as [|x a IH]; intros [|y b] E; cbn in E; try discriminate; auto.
  injection E as E1 E2. f_equal; [destruct x, y; cbn in E1; congruence|apply IH, E2]. Qed.
Lemma sorts_beq_refl : forall a, sorts_beq a a = true.
Proof. induction a as [|[] a IH]; cbn; auto. Qed.

(** instOKP @ Fk T (Fk N M) = bT (instOK T N M) *)
Definition instOKP : Combination := Eval cbv -[soP sigOfP equal] in to_tree (star "p"
  (case3 (Ref "p") none "u" none "T" "NM"
    (case3 (Ref "NM") none "u" none "N" "M"
      (case3 (Val soP @@ fk (sm (Val Lf)) (fk (Val sigOfP @@ Ref "M") (Ref "T"))) (Val 'KI)
         "sg" (op equal @@ Ref "sg" @@ (Val sigOfP @@ Ref "N")) "x" "y" (Val 'KI))))).
Lemma instOKP_ok : forall T N M, instOKP @ Fk T (Fk N M) ==> bT (instOK T N M).
Proof.
  intros T N M. unfold instOK.
  pose proof (soP_ok2 (sigOf M) T) as K1. pose proof (sigOfP_ok M) as K2. pose proof (sigOfP_ok N) as K3.
  destruct (soTs (sigOf M) T) as [sg|] eqn:E; cbn [encOs] in K1.
  - pose proof (equal_eval (sigE sg)).
    destruct (sorts_beq sg (sigOf N)) eqn:Eb.
    + apply sorts_beq_eq in Eb. subst sg. pose proof (equal1_eq (sigE (sigOf N))).
      cbn [bT]; unfold instOKP; evaluate2; repeat first [eassumption | progress evaluate2].
    + assert (D : sigE sg <> sigE (sigOf N)) by (intros D; apply sigE_inj in D; subst; rewrite sorts_beq_refl in Eb; discriminate).
      pose proof (equal1_neq _ _ D).
      cbn [bT]; unfold instOKP; evaluate2; repeat first [eassumption | progress evaluate2].
  - cbn [bT]; unfold instOKP; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

(** numcP @ Fk c N = bT (numc c N) *)
Definition numcP : Combination := Eval cbv -[soP sigOfP] in to_tree (star "p"
  (case3 (Ref "p") none "u" none "c" "N"
    (case3 (Val soP @@ fk (Val Lf) (fk (Val sigOfP @@ Ref "N") (Ref "c"))) (Val 'KI)
       "s" (case3 (Ref "s") (Val 'K) "u" (Val 'KI) "x" "y" (Val 'KI)) "x" "y" (Val 'KI)))).
Lemma numcP_ok : forall c N, numcP @ Fk c N ==> bT (numc c N).
Proof.
  intros c N. unfold numc.
  pose proof (soP_ok1 (sigOf N) c) as K1. pose proof (sigOfP_ok N) as K2.
  destruct (soT (sigOf N) c) as [[|]|]; cbn [encO tagT bT] in *; unfold numcP;
  evaluate2; repeat first [eassumption | progress evaluate2].
Qed.
