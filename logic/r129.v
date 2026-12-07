(** * r129 (2026-12-06): semantic_equal as a tree program, part 2:
    recstep, the dispatcher NQ for the normaliser, and the search. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions booleans department.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46.
From Reflect Require Import r1 r92 r97 r98 r99 r101 r102 r103 r127 r128.
Open Scope string_scope.

Local Ltac sp2 H := destruct (appl_inv _ _ _ _ H) as (? & ? & ?); clear H.
Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].
Local Opaque get_l get_r equal eqF viewQ tinfQ nfS redexS redex1S RN BC.

(** *** recstep at S k *)
Definition rsK (T k : nat) (s X b0 h c Q : Combination) : option Combination :=
  if ceq (nf T k s (comp (at0 c) Q)) (pr ('K1 c) Q) then
    if (ceq X RN && ceq c zero) || (ceq X BC && ceq c tt) then Some (comp b0 Q)
    else if ceq X BC && ceq c ff then Some (comp h Q) else None
  else None.
Definition rsC (T k : nat) (s X b0 h p con X0 Q : Combination) : option Combination :=
  let R := form3 X b0 h in
  match tinfS T s (pr X0 Q) with None => None | Some sXQ =>
  if ceq X RN && ceq con m19.sucp && ceq sXQ (Fk sN p)
     && ceq (nf T k s (comp stepNm (pr X0 Q))) (pr (comp m19.sucp X0) Q)
  then Some (comp (comp h (withI R)) (pr X0 Q)) else None
  end.
Lemma recstep_S : forall T k s X b0 h a Q, recstep T (S k) s X b0 h a Q =
  match tinfS T s Q with None => None | Some p =>
  match viewOf a with
  | VK c => rsK T k s X b0 h c Q
  | VComp con X0 => rsC T k s X b0 h p con X0 Q
  | _ => None end end.
Proof.
  intros. cbn [recstep]. destruct (tinfS T s Q); [|reflexivity]. destruct (viewOf a); reflexivity.
Qed.

Definition andB (x y : Term) : Term := x @@ y @@ Val 'KI.
Definition orB (x y : Term) : Term := x @@ Val 'K @@ y.
Definition eqT (x y : Term) : Term := Val eqF @@ fk x y.
Definition ifB (b A B : Term) : Term := case3 (b @@ Val Lf @@ Val (Sm Lf)) A "u" B "p" "q" none.

(* the base conditions of rsK, on Fk X c *)
Definition condB1 : Combination := Eval cbv -[eqF RN BC] in to_tree
  (star "a" (case3 (Ref "a") none "u" none "X" "c"
    (orB (andB (eqT (Ref "X") (Val RN)) (eqT (Ref "c") (Val zero)))
         (andB (eqT (Ref "X") (Val BC)) (eqT (Ref "c") (Val tt)))))).
Lemma condB1_ok : forall X c, condB1 @ Fk X c ==>
  bt ((ceq X RN && ceq c zero) || (ceq X BC && ceq c tt)).
Proof.
  intros. pose proof (eqF_ok X RN). pose proof (eqF_ok X BC).
  pose proof (eqF_ok c zero). pose proof (eqF_ok c tt).
  destruct (ceq X RN), (ceq X BC), (ceq c zero), (ceq c tt);
    cbn [bt andb orb] in *; unfold condB1, orB, andB, eqT; run.
Qed.
Definition condB2 : Combination := Eval cbv -[eqF RN BC] in to_tree
  (star "a" (case3 (Ref "a") none "u" none "X" "c" (andB (eqT (Ref "X") (Val BC)) (eqT (Ref "c") (Val ff))))).
Lemma condB2_ok : forall X c, condB2 @ Fk X c ==> bt (ceq X BC && ceq c ff).
Proof.
  intros. pose proof (eqF_ok X BC). pose proof (eqF_ok c ff).
  destruct (ceq X BC), (ceq c ff); cbn [bt andb] in *; unfold condB2, andB, eqT; run.
Qed.
Local Opaque condB1 condB2.

Definition rsKQ : Combination := Eval cbv -[eqF condB1 condB2 RN BC] in to_tree
  (star "a" (case3 (Ref "a") none "u" none "self" "r0" (case3 (Ref "r0") none "u" none "k" "r1"
    (case3 (Ref "r1") none "u" none "tf" "r2" (case3 (Ref "r2") none "u" none "s" "r3"
    (case3 (Ref "r3") none "u" none "X" "r4" (case3 (Ref "r4") none "u" none "b0" "r5"
    (case3 (Ref "r5") none "u" none "h" "r6" (case3 (Ref "r6") none "u" none "c" "Q"
      (ifB (eqT (call nfM (fk (Ref "s") (compT (prT (fk (Val Lf) (Ref "c")) (Val 'I)) (Ref "Q"))))
                (prT (fk (Val Lf) (Ref "c")) (Ref "Q")))
         (ifB (Val condB1 @@ fk (Ref "X") (Ref "c")) (sm (compT (Ref "b0") (Ref "Q")))
            (ifB (Val condB2 @@ fk (Ref "X") (Ref "c")) (sm (compT (Ref "h") (Ref "Q"))) none))
         none)))))))))).
Lemma rsKQ_ok : forall self T k s X b0 h c Q, lvl self T k ->
  rsKQ @ Fk self (Fk (ft k) (Fk (ft T) (Fk s (Fk X (Fk b0 (Fk h (Fk c Q))))))) ==> optL (rsK T k s X b0 h c Q).
Proof.
  intros self T k s X b0 h c Q (Hn & _ & _ & _). unfold rsK.
  pose proof (Hn s (comp (at0 c) Q)) as N.
  pose proof (eqF_ok (nf T k s (comp (at0 c) Q)) (pr ('K1 c) Q)) as E0.
  pose proof (condB1_ok X c) as C1. pose proof (condB2_ok X c) as C2.
  destruct (ceq (nf T k s (comp (at0 c) Q)) (pr ('K1 c) Q)),
    ((ceq X RN && ceq c zero) || (ceq X BC && ceq c tt)), (ceq X BC && ceq c ff);
    cbn [bt optL] in *; unfold rsKQ, ifB, eqT; run.
Qed.
Local Opaque rsKQ.

Definition condN : Combination := Eval cbv -[eqF RN BC] in to_tree
  (star "a" (case3 (Ref "a") none "u" none "X" "r0" (case3 (Ref "r0") none "u" none "con" "r1"
    (case3 (Ref "r1") none "u" none "sXQ" "r2" (case3 (Ref "r2") none "u" none "p" "r3"
    (case3 (Ref "r3") none "u" none "m" "r"
      (andB (eqT (Ref "X") (Val RN)) (andB (eqT (Ref "con") (Val m19.sucp))
        (andB (eqT (Ref "sXQ") (fk (Val sN) (Ref "p"))) (eqT (Ref "m") (Ref "r"))))))))))).
Lemma condN_ok : forall X con sXQ p m r,
  condN @ Fk X (Fk con (Fk sXQ (Fk p (Fk m r)))) ==> bt (ceq X RN && ceq con m19.sucp && ceq sXQ (Fk sN p) && ceq m r).
Proof.
  intros. pose proof (eqF_ok X RN). pose proof (eqF_ok con m19.sucp). pose proof (eqF_ok sXQ (Fk sN p)). pose proof (eqF_ok m r).
  destruct (ceq X RN), (ceq con m19.sucp), (ceq sXQ (Fk sN p)), (ceq m r); cbn [bt andb] in *;
    unfold condN, andB, eqT; run.
Qed.
Local Opaque condN.

Definition rsCQ : Combination := Eval cbv -[condN tinfQ] in to_tree
  (star "a" (case3 (Ref "a") none "u" none "self" "r0" (case3 (Ref "r0") none "u" none "k" "r1"
    (case3 (Ref "r1") none "u" none "tf" "r2" (case3 (Ref "r2") none "u" none "s" "r3"
    (case3 (Ref "r3") none "u" none "X" "r4" (case3 (Ref "r4") none "u" none "b0" "r5"
    (case3 (Ref "r5") none "u" none "h" "r6" (case3 (Ref "r6") none "u" none "p" "r7"
    (case3 (Ref "r7") none "u" none "con" "r8" (case3 (Ref "r8") none "u" none "X0" "Q"
      (case3 (tinfT (Ref "s") (prT (Ref "X0") (Ref "Q"))) none "sXQ"
        (ifB (Val condN @@ fk (Ref "X") (fk (Ref "con") (fk (Ref "sXQ") (fk (Ref "p")
               (fk (call nfM (fk (Ref "s") (compT (Val stepNm) (prT (Ref "X0") (Ref "Q")))))
                   (prT (compT (Val m19.sucp) (Ref "X0")) (Ref "Q")))))))
           (sm (compT (compT (Ref "h") (prT (Val 'I) (form3T (Ref "X") (Ref "b0") (Ref "h")))) (prT (Ref "X0") (Ref "Q"))))
           none)
        "p1" "q1" none)))))))))))).
Lemma rsCQ_ok : forall self T k s X b0 h p con X0 Q, lvl self T k ->
  rsCQ @ Fk self (Fk (ft k) (Fk (ft T) (Fk s (Fk X (Fk b0 (Fk h (Fk p (Fk con (Fk X0 Q))))))))) ==>
    optL (rsC T k s X b0 h p con X0 Q).
Proof.
  intros self T k s X b0 h p con X0 Q (Hn & _ & _ & _). unfold rsC. cbv zeta.
  pose proof (tinfQ_ok T s (pr X0 Q)) as T1.
  destruct (tinfS T s (pr X0 Q)) as [sXQ|]; cbn [optL] in T1; [|unfold rsCQ; run].
  pose proof (Hn s (comp stepNm (pr X0 Q))) as N1.
  pose proof (condN_ok X con sXQ p (nf T k s (comp stepNm (pr X0 Q))) (pr (comp m19.sucp X0) Q)) as C1.
  destruct (ceq X RN && ceq con m19.sucp && ceq sXQ (Fk sN p) && ceq (nf T k s (comp stepNm (pr X0 Q))) (pr (comp m19.sucp X0) Q));
    cbn [bt optL] in *; unfold rsCQ, ifB; run.
Qed.
Local Opaque rsCQ.

Definition recstepS : Combination := Eval cbv -[viewQ tinfQ rsKQ rsCQ] in to_tree
  (star "a" (case3 (Ref "a") none "u" none "self" "r0" (case3 (Ref "r0") none "u" none "k" "r1"
    (case3 (Ref "r1") none "u" none "tf" "r2" (case3 (Ref "r2") none "u" none "s" "r3"
    (case3 (Ref "r3") none "u" none "X" "r4" (case3 (Ref "r4") none "u" none "b0" "r5"
    (case3 (Ref "r5") none "u" none "h" "r6" (case3 (Ref "r6") none "u" none "a1" "Q"
      (case3 (tinfT (Ref "s") (Ref "Q")) none "p"
        (case3 (Val viewQ @@ Ref "a1") none
           "c" (Val rsKQ @@ fk (Ref "self") (fk (Ref "k") (fk (Ref "tf") (fk (Ref "s") (fk (Ref "X") (fk (Ref "b0") (fk (Ref "h") (fk (Ref "c") (Ref "Q")))))))))
           "t" "r" (case3 (Ref "t")
              (case3 (Ref "r") none "u" none "con" "X0"
                (Val rsCQ @@ fk (Ref "self") (fk (Ref "k") (fk (Ref "tf") (fk (Ref "s") (fk (Ref "X") (fk (Ref "b0")
                   (fk (Ref "h") (fk (Ref "p") (fk (Ref "con") (fk (Ref "X0") (Ref "Q"))))))))))))
              "t2" none "p1" "q1" none))
        "p1" "q1" none)))))))))).
Lemma recstepS_ok : forall self T k s X b0 h a Q, lvl self T k ->
  recstepS @ Fk self (Fk (ft k) (Fk (ft T) (Fk s (Fk X (Fk b0 (Fk h (Fk a Q))))))) ==>
    optL (recstep T (S k) s X b0 h a Q).
Proof.
  intros self T k s X b0 h a Q L. rewrite recstep_S. pose proof (tinfQ_ok T s Q) as T1.
  destruct (tinfS T s Q) as [p|]; cbn [optL] in T1; [|unfold recstepS; run].
  pose proof (viewQ_ok a) as V.
  destruct (viewOf a) as [con X0|? ?|? ? ?|c|]; cbn [encV optL] in *; try (unfold recstepS; run; fail).
  - pose proof (rsCQ_ok self T k s X b0 h p con X0 Q L). unfold recstepS; run.
  - pose proof (rsKQ_ok self T k s X b0 h c Q L). unfold recstepS; run.
Qed.
Local Opaque recstepS.

(** *** The dispatcher *)
Definition N_body : Combination := Eval cbv -[nfS redexS redex1S recstepS] in to_tree
  (star "self" (star "a" (case3 (Ref "a") none "u" none "md" "r"
    (case3 (Ref "r") none "u" none "kf" "r2" (case3 (Ref "r2") none "u" none "tf" "args"
      (case3 (Ref "kf")
         (case3 (Ref "md") (case3 (Ref "args") none "u" none "s" "e" (Ref "e")) "m1" none "p" "q" none)
       "k"
         (star "x" (case3 (Ref "md") (Val nfS @@ Ref "x")
            "m1" (case3 (Ref "m1") (Val redexS @@ Ref "x")
                  "m2" (case3 (Ref "m2") (Val redex1S @@ Ref "x") "m3" (Val recstepS @@ Ref "x") "p" "q" none)
                  "p" "q" none)
            "p" "q" none)
          @@ fk (Ref "self") (fk (Ref "k") (fk (Ref "tf") (Ref "args"))))
       "p" "q" none)))))).
Definition NQ : Combination := Z N_body.

Theorem NQ_lvl : forall T k, lvl NQ T k.
Proof.
  intros T. induction k as [|k IH].
  - split; [|split; [|split]]; intros; apply Z_unfold; fold NQ; cbn [ft nf redex redex1 recstep optL];
      unfold N_body, nfM, rxM, r1M, rsM; run.
  - split; [|split; [|split]]; intros; apply Z_unfold; fold NQ; cbn [ft].
    + pose proof (nfS_ok NQ T k s e IH). unfold N_body, nfM; run.
    + pose proof (redexS_ok NQ T k s e IH). unfold N_body, rxM; run.
    + pose proof (redex1S_ok NQ T k s e IH). unfold N_body, r1M; run.
    + pose proof (recstepS_ok NQ T k s X b0 h a Q IH). unfold N_body, rsM; run.
Qed.
Local Opaque NQ.

Corollary NQ_nf : forall T k s e, NQ @ Fk nfM (Fk (ft k) (Fk (ft T) (Fk s e))) ==> nf T k s e.
Proof. intros T k. exact (proj1 (NQ_lvl T k)). Qed.
