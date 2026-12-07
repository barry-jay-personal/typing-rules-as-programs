(** * r43 (2026-12-03): the checker of r42 as a tree program, proved to compute
    what [chkT] computes, at every tree. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing.
From Reflect Require Import r28 r42.
Open Scope string_scope.

Definition fk (a b : Term) : Term := Val Lf @@ a @@ b.
Definition sm (a : Term) : Term := Val Lf @@ a.
Definition tri (f0 : Term) (f1 : string -> Term) (f2 : string -> string -> Term) (t : Term) (u a b : string) : Term :=
  ''triage[f0, star u (f1 u), star a (star b (f2 a b))] @@ t.

(** nthP @ (Fk n T) = nthT n T *)
Definition nth_body : Combination := Eval cbn in to_tree
  (star "rec" (star "p" (''triage[Val Lf, star "u" (Val Lf), star "n" (star "T"
    (''triage[ ''triage[Val Lf, star "u" (Val Lf), star "t" (star "R" (Ref "t"))] @@ Ref "T",
               star "m" (''triage[Val Lf, star "u" (Val Lf), star "t" (star "R" (Ref "rec" @@ fk (Ref "m") (Ref "R")))] @@ Ref "T"),
               star "a" (star "b" (''triage[Val Lf, star "u" (Val Lf), star "t" (star "R" (Ref "t"))] @@ Ref "T"))]
      @@ Ref "n"))] @@ Ref "p"))).
Definition nthP : Combination := Z nth_body.

(** mapcpP @ (Fk T0 T) = mapcpT T0 T *)
Definition mapcp_body : Combination := Eval cbn in to_tree
  (star "rec" (star "p" (''triage[Val Lf, star "u" (Val Lf), star "T0" (star "T"
    (''triage[Val Lf, star "u" (Val Lf),
              star "g" (star "R" (fk (fk (fk (Ref "g") (Ref "T")) (Val Lf)) (Ref "rec" @@ fk (Ref "R") (Ref "T"))))]
      @@ Ref "T0"))] @@ Ref "p"))).
Definition mapcpP : Combination := Z mapcp_body.

Definition run (e : Combination) : option Combination := runp 9000 e.
Example t_nth : run (nthP @ Fk (Sm Lf) (Fk (Sm Lf) (Fk (Sm (Sm Lf)) Lf))) = Some (nthT (Sm Lf) (Fk (Sm Lf) (Fk (Sm (Sm Lf)) Lf))).
Proof. vm_compute. reflexivity. Qed.
Example t_mapcp : run (mapcpP @ Fk (Fk Lf (Fk (Sm Lf) Lf)) (Fk (Sm (Sm Lf)) Lf)) = Some (mapcpT (Fk Lf (Fk (Sm Lf) Lf)) (Fk (Sm (Sm Lf)) Lf)).
Proof. vm_compute. reflexivity. Qed.

Lemma nthP_ok : forall n T, nthP @ Fk n T ==> nthT n T.
Proof.
  induction n as [|m IH|a _ b _]; intros [|u|t R]; unfold nthP; apply Z_unfold; unfold nth_body; cbn [nthT];
  evaluate2; try (fold nthP; first [exact (IH R)|evaluate2]).
Qed.
Lemma mapcpP_ok : forall T0 T, mapcpP @ Fk T0 T ==> mapcpT T0 T.
Proof.
  induction T0 as [|u _|g _ R IH]; intros T; unfold mapcpP; apply Z_unfold; unfold mapcp_body; cbn [mapcpT];
  evaluate2; try (fold mapcpP; first [exact (IH T)|evaluate2]).
Qed.

(** A case analysis whose branches run only when chosen: each branch is
    abstracted over its free names, chosen, and then applied to them (as in r12, r24). *)
Fixpoint fv (t : Term) : list string := match t with Ref y => [y] | Val _ => [] | App a b => fv a ++ fv b end.
Fixpoint uniq (l : list string) : list string :=
  match l with [] => [] | x :: l => let r := uniq l in if existsb (String.eqb x) r then r else x :: r end.
Definition rmv (x : string) (l : list string) : list string := filter (fun y => negb (String.eqb x y)) l.
Definition stars (vs : list string) (t : Term) : Term := fold_right star t vs.
Definition refs (h : Term) (vs : list string) : Term := fold_left (fun acc v => acc @@ Ref v) vs h.
Definition case3 (s : Term) (L : Term) (x : string) (S : Term) (y z : string) (F : Term) : Term :=
  let vs := uniq (fv L ++ rmv x (fv S) ++ rmv y (rmv z (fv F))) in
  refs (''triage[stars vs L, star x (stars vs S), star y (star z (stars vs F))] @@ s) vs.
Definition none : Term := Val Lf.

(** lawP @ A = Lf when lawT A = None, and Sm B when lawT A = Some B. *)
Definition optL (o : option Combination) : Combination := match o with Some B => Sm B | None => Lf end.
Definition lawP : Combination := Eval cbv -[nthP mapcpP] in to_tree (star "A"
  (case3 (Ref "A") none "u" none "A1" "A2"
    (case3 (Ref "A2")
      (case3 (Ref "A1") none "u" none "H" "T"
        (case3 (Ref "H")
           (sm (Val Lf))
           "h1" (case3 (Ref "h1") none "n" (sm (Val nthP @@ fk (Ref "n") (Ref "T"))) "x" "y" none)
           "H1" "H2"
           (case3 (Ref "H2")
              (case3 (Ref "H1") none "u" none "H0" "T0" (sm (fk (fk (Ref "H0") (Val mapcpP @@ fk (Ref "T0") (Ref "T"))) (Val Lf))))
              "w" (case3 (Ref "H1") none "u" none "G" "Hs"
                     (case3 (Ref "T") none "u" none "t" "R"
                        (case3 (Ref "t")
                           (sm (fk (fk (Ref "G") (Ref "R")) (Val Lf)))
                           "u" none
                           "t1" "t2"
                           (case3 (Ref "t2")
                              (case3 (Ref "t1") none "u" none "s" "u2"
                                 (case3 (Ref "s") none
                                    "s1" (case3 (Ref "s1")
                                            (case3 (Ref "u2") none "u" none "a" "zz"
                                               (case3 (Ref "zz")
                                                  (sm (fk (fk (Ref "Hs") (fk (Ref "a") (fk (fk (fk (Ref "H") (fk (Ref "a") (Ref "R"))) (Val Lf)) (Ref "R")))) (Val Lf)))
                                                  "u" none "x" "y" none))
                                            "u" none "x" "y" none)
                                    "x" "y" none))
                              "u" none "x" "y" none))))
              "x" "y" none)))
      "u" none "x" "y" none))).

Example t_law1 : run (lawP @ Fk (Fk (Sm (Sm Lf)) (Fk (Sm Lf) Lf)) Lf) = Some (optL (lawT (Fk (Fk (Sm (Sm Lf)) (Fk (Sm Lf) Lf)) Lf))).
Proof. vm_compute. reflexivity. Qed.
Definition addT : Combination := Fk (Fk (Sm (Sm Lf)) (Fk (Fk (Sm Lf) (Fk (Sm (Sm (Sm Lf))) Lf)) Lf)) (Sm Lf).
Example t_law2 : run (lawP @ Fk (Fk addT (Fk Lf (Fk (Sm (Sm Lf)) Lf))) Lf) = Some (optL (lawT (Fk (Fk addT (Fk Lf (Fk (Sm (Sm Lf)) Lf))) Lf))).
Proof. vm_compute. reflexivity. Qed.
Example t_law3 : let A := Fk (Fk addT (Fk (Fk (Fk (Sm Lf) (Fk (Sm (Sm Lf)) Lf)) Lf) (Fk (Sm (Sm (Sm Lf))) Lf))) Lf in
  run (lawP @ A) = Some (optL (lawT A)).
Proof. vm_compute. reflexivity. Qed.

Lemma lawP_ok : forall A, lawP @ A ==> optL (lawT A).
Proof.
  intros A. unfold lawT.
  repeat match goal with |- context [match ?x with Lf => _ | Sm _ => _ | Fk _ _ => _ end] => destruct x end;
  cbn [optL]; unfold lawP;
  evaluate2; repeat first [apply nthP_ok | apply mapcpP_ok | progress evaluate2].
Qed.

(** ** The checker: checkP @ Fk Lf C = optS (chkT C), checkP @ Fk (Sm Lf) C = optS (chkTs C). *)
Definition optS (o : option Combination) : Combination := match o with Some s => s | None => Lf end.
Definition rcall (fl x : Term) : Term := Ref "rec" @@ fk fl x.
Definition IFeq (a b th : Term) : Term := op equal @@ a @@ b @@ th @@ none.

Definition chk_term : Term :=
  star "rec" (star "p"
  (case3 (Ref "p") none "u" none "fl" "C"
    (case3 (Ref "fl")
       (* chkT *)
       (case3 (Ref "C") none "u" none "C1" "C2"
          (case3 (Ref "C1")
             (fk (Ref "C2") (Ref "C2"))
             "c1" (case3 (Ref "c1")
                     (case3 (rcall (Val Lf) (Ref "C2")) none "u" none "A" "B" (fk (Ref "B") (Ref "A")))
                     "c2" (case3 (Ref "c2")
                             (case3 (Val lawP @@ Ref "C2") none "B" (fk (Ref "C2") (Ref "B")) "x" "y" none)
                             "u" none "x" "y" none)
                     "x" "y" none)
             "D1" "D2"
             (case3 (Ref "C2")
                (case3 (rcall (Val Lf) (Ref "D1")) none "u" none "A" "B"
                   (case3 (rcall (Val Lf) (Ref "D2")) none "u" none "B2" "D"
                      (IFeq (Ref "B") (Ref "B2") (fk (Ref "A") (Ref "D")))))
                "w" (case3 (Ref "w")
                       (case3 (rcall (sm (Val Lf)) (Ref "D2")) none "u" none "T" "T2"
                          (fk (fk (fk (Ref "D1") (Ref "T")) (Val Lf)) (fk (fk (Ref "D1") (Ref "T2")) (Val Lf))))
                       "u" (case3 (rcall (Val Lf) (Ref "D1")) none "u" none "H" "H2"
                              (fk (fk (fk (Ref "H") (Ref "D2")) (Val Lf)) (fk (fk (Ref "H2") (Ref "D2")) (Val Lf))))
                       "x" "y" none)
                "x" "y" none)))
       (* chkTs *)
       "u" (case3 (Ref "C") (fk (Val Lf) (Val Lf)) "u" none "C1" "Cs1"
              (case3 (rcall (Val Lf) (Ref "C1")) none "u" none "A" "B"
                 (case3 (rcall (sm (Val Lf)) (Ref "Cs1")) none "u" none "T" "T2"
                    (fk (fk (Ref "A") (Ref "T")) (fk (Ref "B") (Ref "T2"))))))
       "x" "y" none))).
Definition chk_body : Combination := Eval cbv -[lawP equal] in to_tree chk_term.
Definition checkP : Combination := Z chk_body.

(** Tests: certificates for 0 + x = x and (x+1) + y = (x + y) + 1. *)
Definition Zt := Lf. Definition St := Sm Lf. Definition Pt (i : nat) := Sm (Sm (Nat.iter i Sm Lf)).
Definition cpT (H T : Combination) := Fk (Fk H T) Lf.
Definition addR := Fk (Fk (Pt 0) (cpT St (Fk (Pt 1) Lf))) (Sm Lf).
Definition c_zero_plus := Fk (Fk (Fk (Sm (Sm Lf)) (cpT addR (Fk Zt (Fk (Pt 0) Lf)))) (Fk (Sm (Sm Lf)) (cpT (Pt 0) (Fk (Pt 0) Lf)))) Lf.
Example t_chk1 : run (checkP @ Fk Lf c_zero_plus) = Some (optS (chkT c_zero_plus)). Proof. vm_compute. reflexivity. Qed.
Definition c_sym := Fk (Sm Lf) c_zero_plus.
Example t_chk2 : run (checkP @ Fk Lf c_sym) = Some (optS (chkT c_sym)). Proof. vm_compute. reflexivity. Qed.
Definition c_cong := Fk (Fk St (Fk c_zero_plus Lf)) (Sm Lf).
Example t_chk3 : run (checkP @ Fk Lf c_cong) = Some (optS (chkT c_cong)). Proof. vm_compute. reflexivity. Qed.
Definition c_bad := Fk (Fk c_zero_plus c_zero_plus) Lf.
Example t_chk4 : run (checkP @ Fk Lf c_bad) = Some (optS (chkT c_bad)). Proof. vm_compute. reflexivity. Qed.

Lemma ceqT_false : forall a b, ceqT a b = false -> a <> b.
Proof. intros a b E. unfold ceqT in E. destruct (combination_eq_dec a b); [discriminate|assumption]. Qed.

Lemma checkP_ok_n : forall n C, csz C <= n ->
  checkP @ Fk Lf C ==> optS (chkT C) /\ checkP @ Fk (Sm Lf) C ==> optS (chkTs C).
Proof.
  induction n as [|n IH]; intros C Hs; [destruct C; cbn in Hs; lia|].
  split; destruct C as [|C0|C1 C2]; cbn [chkT chkTs];
  repeat match goal with |- context [match ?x with _ => _ end] => let V := fresh "V" in destruct x eqn:V end;
  repeat match goal with
  | V : chkT ?D = ?r |- _ =>
      let K := fresh "K" in pose proof (proj1 (IH D ltac:(cbn [csz] in Hs; lia))) as K; rewrite V in K; cbn [optS] in K; clear V
  | V : chkTs ?D = ?r |- _ =>
      let K := fresh "K" in pose proof (proj2 (IH D ltac:(cbn [csz] in Hs; lia))) as K; rewrite V in K; cbn [optS] in K; clear V
  | V : lawT ?A = ?r |- _ =>
      let K := fresh "K" in pose proof (lawP_ok A) as K; rewrite V in K; cbn [optL] in K; clear V
  | V : ceqT ?a ?b = true |- _ => pose proof (equal_eval a); pose proof (equal1_eq a); apply ceqT_true in V; subst
  | V : ceqT ?a ?b = false |- _ => apply ceqT_false in V; pose proof (equal_eval a); pose proof (equal1_neq a b V); clear V
  end;
  cbn [optS]; unfold checkP; apply Z_unfold; fold checkP; unfold chk_body;
  evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Theorem checkP_ok : forall C, checkP @ Fk Lf C ==> optS (chkT C).
Proof. intros C. exact (proj1 (checkP_ok_n (csz C) C (le_n _))). Qed.

(** What the checker program returns, other than a leaf, is a true equation. *)
Theorem checkP_sound : forall C S, checkP @ Fk Lf C ==> S -> S <> Lf -> exists A B, S = Fk A B /\ UT A B.
Proof.
  intros C S E N. pose proof (eval_deterministic _ _ E _ (checkP_ok C)) as ->.
  destruct (chkT C) as [S'|] eqn:Ec; [|cbn in N; contradiction].
  exact (chkT_sound C S' Ec).
Qed.
Print Assumptions checkP_sound.
