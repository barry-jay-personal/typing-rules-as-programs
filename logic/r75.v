(** * r75 (2026-12-04): the helpers of the boolean checker (r73) as tree programs.
    As r61: lawLBP (r61's lawLP, then the boolean laws lawBoolP), indBP
    (independence of the first argument, the boolean recursion reading it),
    soBP (sorts over signatures as tuples of tags: Lf number, Sm Lf list,
    Fk Lf Lf boolean), canonBP and sigOfBP, instOKBP and numcBP.  Each is
    proved to compute its Rocq function at every input. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing.
From Reflect Require Import r28 r42 r43 r45 r46 r48 r49 r51 r53 r54 r57 r59 r60 r61 r73 r74.
Open Scope string_scope.

Ltac pose_tag3_equal :=
  pose proof (equal_eval Lf); pose proof (equal_eval (Sm Lf)); pose proof (equal_eval (Fk Lf Lf));
  pose proof (equal1_eq Lf); pose proof (equal1_eq (Sm Lf)); pose proof (equal1_eq (Fk Lf Lf));
  pose proof (equal1_neq Lf (Sm Lf) ltac:(discriminate)); pose proof (equal1_neq (Sm Lf) Lf ltac:(discriminate));
  pose proof (equal1_neq Lf (Fk Lf Lf) ltac:(discriminate)); pose proof (equal1_neq (Fk Lf Lf) Lf ltac:(discriminate));
  pose proof (equal1_neq (Sm Lf) (Fk Lf Lf) ltac:(discriminate)); pose proof (equal1_neq (Fk Lf Lf) (Sm Lf) ltac:(discriminate)).

(** ** Laws *)
Definition lawBoolP : Combination := Eval cbv in to_tree (star "A"
  (case3 (Ref "A") none "u" none "A1" "A2"
    (case3 (Ref "A2")
      (case3 (Ref "A1") none "u" none "Hd" "T"
        (case3 (Ref "Hd") none "u" none "h1" "h2"
          (case3 (Ref "h1")
             (case3 (Ref "h2") none "u" (sm (Ref "Hd")) "x" "y" (sm (Ref "Hd")))
             "h3" (case3 (Ref "h3") none "u" none "G" "H"
                    (case3 (Ref "h2")
                       (case3 (Ref "T") none "u" none "t" "R"
                          (case3 (Ref "t") none "u" none "t1" "t2"
                             (case3 (Ref "t1")
                                (case3 (Ref "t2") none "u" (sm (cpTt (Ref "G") (Ref "R"))) "x" "y" (sm (cpTt (Ref "H") (Ref "R"))))
                                "u" none "x" "y" none)))
                       "u" none "x" "y" none))
             "x" "y" none)))
      "u" none "x" "y" none))).
Lemma lawBoolP_ok : forall A, lawBoolP @ A ==> optL (lawBool A).
Proof.
  intros A. unfold lawBool.
  repeat match goal with |- context [match ?x with Lf => _ | Sm _ => _ | Fk _ _ => _ end] => destruct x end;
  cbn [optL]; unfold lawBoolP; evaluate2; repeat progress evaluate2.
Qed.

Definition lawLBP : Combination := Eval cbv -[lawLP lawBoolP] in to_tree (star "A"
  (case3 (Val lawLP @@ Ref "A") (Val lawBoolP @@ Ref "A") "B" (sm (Ref "B")) "x" "y" none)).
Lemma lawLBP_ok : forall A, lawLBP @ A ==> optL (lawLB A).
Proof.
  intros A. unfold lawLB. pose proof (lawLP_ok A) as K1. pose proof (lawBoolP_ok A) as K2.
  destruct (lawL A) eqn:E1; cbn [optL] in *; unfold lawLBP;
  evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

(** ** Independence of the first argument *)
Definition indB_body : Combination := Eval cbv in to_tree
  (star "rec" (star "p" (case3 (Ref "p") none "u" none "fl" "t"
    (case3 (Ref "fl")
       (case3 (Ref "t") (Val 'K)
          "u" (case3 (Ref "u") (Val 'KI) "n" (case3 (Ref "n") (Val 'KI) "m" (Val 'K) "x" "y" (Val 'KI)) "x" "y" (Val 'K))
          "a" "b" (case3 (Ref "a") (Val 'K)
                     "a1" (case3 (Ref "a1") (case3 (Ref "b") (Val 'KI) "u" (Val 'K) "x" "y" (Val 'K)) "u" (Val 'K)
                             "x" "y" (case3 (Ref "b") (Val 'KI) "u" (Val 'K) "x" "y" (Val 'K)))
                     "H" "T"
                     (case3 (Ref "b") (Ref "rec" @@ fk (sm (Val Lf)) (Ref "T")) "u" (Val 'KI) "x" "y" (Val 'KI))))
       "u" (case3 (Ref "t") (Val 'K) "u" (Val 'K) "a" "T"
              (IFb (Ref "rec" @@ fk (Val Lf) (Ref "a")) (Ref "rec" @@ fk (sm (Val Lf)) (Ref "T")) (Val 'KI)))
       "x" "y" none)))).
Definition indBP : Combination := Z indB_body.
Lemma indBP_ok_n : forall n t, csz t <= n -> indBP @ Fk Lf t ==> bT (indBT t) /\ indBP @ Fk (Sm Lf) t ==> bT (indBTs t).
Proof.
  induction n as [|n IH]; intros t Hs; [destruct t; cbn in Hs; lia|].
  split; destruct t as [|u|a b]; cbn [indBT indBTs];
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
  repeat match goal with
  | |- context [indBTs ?T] => is_var T; let K := fresh "K" in pose proof (proj2 (IH T ltac:(cbn [csz] in Hs; lia))) as K;
       destruct (indBTs T); revert K
  | |- context [indBT ?T] => is_var T; let K := fresh "K" in pose proof (proj1 (IH T ltac:(cbn [csz] in Hs; lia))) as K;
       destruct (indBT T); revert K
  end; intros;
  cbn [bT andb] in *; unfold indBP; apply Z_unfold; fold indBP; unfold indB_body;
  evaluate2; repeat first [eassumption | progress evaluate2].
Qed.
Lemma indBP_ok : forall t, indBP @ Fk (Sm Lf) t ==> bT (indBTs t).
Proof. intros t. exact (proj2 (indBP_ok_n _ t (le_n _))). Qed.

(** ** Sorts: signatures as tuples of tags (number Lf, list Sm Lf, boolean Fk Lf Lf) *)
Definition sigEB (sig : list sort3) : Combination := tupT (map tagTB sig).
Definition encOB (o : option sort3) : Combination := match o with Some s => Sm (tagTB s) | None => Lf end.
Definition encOsB (o : option (list sort3)) : Combination := match o with Some sg => Sm (sigEB sg) | None => Lf end.

Lemma nthOP_okB : forall n sig, nthOP @ Fk n (sigEB sig) ==> encOB (nth_error sig (natOf n)).
Proof.
  induction n as [|m IH|a _ b _]; intros [|s sig]; cbn [natOf nth_error sigEB tupT map encOB];
  unfold nthOP; apply Z_unfold; unfold nthO_body; evaluate2;
  repeat first [fold nthOP; apply IH | progress evaluate2].
Qed.

Definition soB_body : Combination := Eval cbv -[equal nthOP] in to_tree
  (star "rec" (star "p" (case3 (Ref "p") none "u" none "fl" "X"
    (case3 (Ref "X") none "u" none "S" "t"
      (case3 (Ref "fl")
        (* soB *)
        (case3 (Ref "t")
          (Val (Sm Lf))
          "u" (case3 (Ref "u")
                (case3 (Ref "S") none "z" none "s" "S2" (case3 (Ref "s") (Val (Sm Lf)) "z" none "x" "y" none))
                "n" (Val nthOP @@ fk (Ref "n") (Ref "S"))
                "x" "y" none)
          "a" "b" (case3 (Ref "a")
                (case3 (Ref "b") (Val (Sm (Sm Lf))) "z" (Val (Sm (Fk Lf Lf))) "x" "y" (Val (Sm (Fk Lf Lf))))
                "a1" (case3 (Ref "a1")
                        (case3 (Ref "b")
                          (case3 (Ref "S") none "z" none "s0" "S1"
                            (case3 (Ref "s0")
                              (case3 (Ref "S1") none "z" none "s1" "S2"
                                (case3 (Ref "s1") none "z" (Val (Sm (Sm Lf))) "x" "y" none))
                              "z" none "x" "y" none))
                          "z" none "x" "y" none)
                        "z" none
                        "G" "H"
                        (case3 (Ref "b")
                          (case3 (Ref "S") none "z" none "s0" "ps"
                            (case3 (Ref "s0") none "z" none "x" "y"
                              (case3 (Ref "rec" @@ fk (Val Lf) (fk (Ref "ps") (Ref "G"))) none
                                 "R" (case3 (Ref "rec" @@ fk (Val Lf) (fk (Ref "ps") (Ref "H"))) none
                                        "R2" (IFe (Ref "R") (Ref "R2") (sm (Ref "R"))) "x" "y" none)
                                 "x" "y" none)))
                          "z" none "x" "y" none))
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
        (* soBs *)
        "u" (case3 (Ref "t") (Val (Sm Lf)) "z" none "a" "T2"
              (case3 (Ref "rec" @@ fk (Val Lf) (fk (Ref "S") (Ref "a"))) none
                 "s" (case3 (Ref "rec" @@ fk (sm (Val Lf)) (fk (Ref "S") (Ref "T2"))) none
                        "sg" (sm (fk (Ref "s") (Ref "sg"))) "x" "y" none)
                 "x" "y" none))
        "x" "y" none))))).
Definition soBP : Combination := Z soB_body.

Example t_soB1 : run (soBP @ Fk Lf (Fk (sigEB [SB; SL]) (ite3 P0 Pr1 Pr1))) = Some (encOB (soB [SB; SL] (ite3 P0 Pr1 Pr1))).
Proof. vm_compute. reflexivity. Qed.
Example t_soB2 : run (soBP @ Fk Lf (Fk (sigEB [SB; SB]) (and2 (not1 P0) Pr1))) = Some (encOB (soB [SB; SB] (and2 (not1 P0) Pr1))).
Proof. vm_compute. reflexivity. Qed.

Lemma soBP_ok_n : forall n t, csz t <= n -> forall sig,
  soBP @ Fk Lf (Fk (sigEB sig) t) ==> encOB (soB sig t) /\ soBP @ Fk (Sm Lf) (Fk (sigEB sig) t) ==> encOsB (soBs sig t).
Proof.
  induction n as [|n IH]; intros t Hs sig; [destruct t; cbn in Hs; lia|].
  split; destruct t as [|u|a b]; cbn [soB soBs];
  repeat match goal with
  | |- context [match ?x with _ => _ end] => is_var x; destruct x
  | |- context [soBs ?g ?u] => let V := fresh "V" in destruct (soBs g u) eqn:V
  | |- context [soB ?g ?u] => let V := fresh "V" in destruct (soB g u) eqn:V
  end;
  repeat match goal with
  | V : soB ?g ?u = ?r |- _ =>
      let K := fresh "K" in pose proof (proj1 (IH u ltac:(cbn [csz] in Hs; lia) g)) as K; rewrite V in K; clear V
  | V : soBs ?g ?u = ?r |- _ =>
      let K := fresh "K" in pose proof (proj2 (IH u ltac:(cbn [csz] in Hs; lia) g)) as K; rewrite V in K; clear V
  end;
  repeat match goal with s : sort3 |- _ => destruct s end;
  cbn [sigEB tupT map tagTB encOB encOsB sort3_beq nth_error] in *;
  pose_tag3_equal;
  unfold soBP; apply Z_unfold; fold soBP; unfold soB_body;
  evaluate2; repeat first [eassumption | apply nthOP_okB | progress evaluate2].
Qed.
Lemma soBP_ok1 : forall sig t, soBP @ Fk Lf (Fk (sigEB sig) t) ==> encOB (soB sig t).
Proof. intros sig t. exact (proj1 (soBP_ok_n _ t (le_n _) sig)). Qed.
Lemma soBP_ok2 : forall sig t, soBP @ Fk (Sm Lf) (Fk (sigEB sig) t) ==> encOsB (soBs sig t).
Proof. intros sig t. exact (proj2 (soBP_ok_n _ t (le_n _) sig)). Qed.

(** canonBP @ L = sigEB (tagsOfB L);  sigOfBP @ M = sigEB (sigOfB M) *)
Definition canonB_body : Combination := Eval cbv in to_tree
  (star "rec" (star "L" (case3 (Ref "L") (Val Lf) "u" (Val Lf) "t" "L2"
     (fk (case3 (Ref "t") (Val Lf) "u" (Val (Sm Lf)) "x" "y" (Val (Fk Lf Lf))) (Ref "rec" @@ Ref "L2"))))).
Definition canonBP : Combination := Z canonB_body.
Lemma canonBP_ok : forall L, canonBP @ L ==> sigEB (tagsOfB L).
Proof.
  induction L as [|u _|t _ L2 IH]; cbn [tagsOfB sigEB map tupT]; unfold canonBP; apply Z_unfold; unfold canonB_body;
  [evaluate2|evaluate2|destruct t; cbn [tagTB]; evaluate2; repeat first [fold canonBP; apply IH | progress evaluate2]].
Qed.
Definition sigOfBP : Combination := Eval cbv -[canonBP] in to_tree (star "M"
  (case3 (Ref "M") (Val Lf) "L" (Val canonBP @@ Ref "L") "x" "y" (Val Lf))).
Lemma sigOfBP_ok : forall M, sigOfBP @ M ==> sigEB (sigOfB M).
Proof.
  intros [|L|a b]; cbn [sigOfB sigEB map tupT]; unfold sigOfBP; evaluate2;
  repeat first [apply canonBP_ok | progress evaluate2].
Qed.

Lemma sigEB_inj : forall a b, sigEB a = sigEB b -> a = b.
Proof. induction a as [|x a IH]; intros [|y b] E; cbn in E; try discriminate; auto.
  injection E as E1 E2. f_equal; [destruct x, y; cbn in E1; congruence|apply IH, E2]. Qed.
Lemma sorts3_beq_refl : forall a, sorts3_beq a a = true.
Proof. induction a as [|[] a IH]; cbn; auto. Qed.

(** instOKBP @ Fk T (Fk N M) = bT (instOKB T N M) *)
Definition instOKBP : Combination := Eval cbv -[soBP sigOfBP equal] in to_tree (star "p"
  (case3 (Ref "p") none "u" none "T" "NM"
    (case3 (Ref "NM") none "u" none "N" "M"
      (case3 (Val soBP @@ fk (sm (Val Lf)) (fk (Val sigOfBP @@ Ref "M") (Ref "T"))) (Val 'KI)
         "sg" (op equal @@ Ref "sg" @@ (Val sigOfBP @@ Ref "N")) "x" "y" (Val 'KI))))).
Lemma instOKBP_ok : forall T N M, instOKBP @ Fk T (Fk N M) ==> bT (instOKB T N M).
Proof.
  intros T N M. unfold instOKB.
  pose proof (soBP_ok2 (sigOfB M) T) as K1. pose proof (sigOfBP_ok M) as K2. pose proof (sigOfBP_ok N) as K3.
  destruct (soBs (sigOfB M) T) as [sg|] eqn:E; cbn [encOsB] in K1.
  - pose proof (equal_eval (sigEB sg)).
    destruct (sorts3_beq sg (sigOfB N)) eqn:Eb.
    + apply sorts3_beq_eq in Eb. subst sg. pose proof (equal1_eq (sigEB (sigOfB N))).
      cbn [bT]; unfold instOKBP; evaluate2; repeat first [eassumption | progress evaluate2].
    + assert (D : sigEB sg <> sigEB (sigOfB N)) by (intros D; apply sigEB_inj in D; subst; rewrite sorts3_beq_refl in Eb; discriminate).
      pose proof (equal1_neq _ _ D).
      cbn [bT]; unfold instOKBP; evaluate2; repeat first [eassumption | progress evaluate2].
  - cbn [bT]; unfold instOKBP; evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

(** numcBP @ Fk c N = bT (numcB c N) *)
Definition numcBP : Combination := Eval cbv -[soBP sigOfBP] in to_tree (star "p"
  (case3 (Ref "p") none "u" none "c" "N"
    (case3 (Val soBP @@ fk (Val Lf) (fk (Val sigOfBP @@ Ref "N") (Ref "c"))) (Val 'KI)
       "s" (case3 (Ref "s") (Val 'K) "u" (Val 'KI) "x" "y" (Val 'KI)) "x" "y" (Val 'KI)))).
Lemma numcBP_ok : forall c N, numcBP @ Fk c N ==> bT (numcB c N).
Proof.
  intros c N. unfold numcB.
  pose proof (soBP_ok1 (sigOfB N) c) as K1. pose proof (sigOfBP_ok N) as K2.
  destruct (soB (sigOfB N) c) as [[| |]|]; cbn [encOB tagTB bT] in *; unfold numcBP;
  evaluate2; repeat first [eassumption | progress evaluate2].
Qed.

Definition r75_results := (lawLBP_ok, indBP_ok, soBP_ok1, soBP_ok2, sigOfBP_ok, instOKBP_ok, numcBP_ok).
