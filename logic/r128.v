(** * r128 (2026-12-06): semantic_equal of r127 as a tree program.
    Each part is a tree program proved to compute its Rocq function, as in
    r103.  Encodings: fuel k is the tree Sm^k Lf; an option is Lf (None) or
    Sm x (Some x); a boolean is bt b (K or KI); a view is encV. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions booleans department.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46.
From Reflect Require Import r1 r92 r97 r98 r99 r101 r102 r103 r127.
Open Scope string_scope.

Local Ltac sp2 H := destruct (appl_inv _ _ _ _ H) as (? & ? & ?); clear H.
Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].
Local Opaque get_l get_r equal.
Local Ltac detx := repeat match goal with
  H1 : ?e ==> ?x, H2 : ?e ==> ?y |- _ =>
    tryif constr_eq x y then fail else
    (pose proof (eval_deterministic _ _ H1 _ H2) as ?E; clear H2;
     first [discriminate E | injection E as ?E; subst | subst])
  end.
Local Ltac clash := try (match goal with E1 : ?e = ?a, E2 : ?e = ?b |- _ =>
  tryif constr_eq a b then fail else (rewrite E1 in E2; discriminate E2) end).

(** ** Equality on a fork, so that the opaque program has one argument *)
Definition eqF : Combination := Eval cbv -[equal] in to_tree
  (star "a" (case3 (Ref "a") none "u" none "x" "y" (Val equal @@ Ref "x" @@ Ref "y"))).
Lemma eqF_ok : forall x y, eqF @ Fk x y ==> bt (ceq x y).
Proof.
  intros x y. pose proof (equal_bt x y) as E; sp2 E. rewrite ceq_dec_eq. unfold eqF; run.
Qed.
Local Opaque eqF.

(** ** Views *)
Definition encV (v : view) : Combination :=
  match v with
  | VAtom => Lf
  | VK c => Sm c
  | VComp f g => Fk Lf (Fk f g)
  | VPr f g => Fk (Sm Lf) (Fk f g)
  | VF3 X b h => Fk (Sm (Sm Lf)) (Fk X (Fk b h))
  end.

(** the shape tests of viewOf, after the atom test *)
Definition shape (e : Combination) : view :=
  match e with
  | Fk (Sm (Fk Lf f)) g => VComp f g
  | Fk (Sm (Fk (Sm (Fk (Sm (Fk Lf X)) i)) (Fk Lf b))) (Fk Lf h) => if ceq i 'I then VF3 X b h else VAtom
  | Fk (Sm (Fk (Sm (Fk Lf pp)) f)) g => if ceq pp 'pair then VPr f g else VAtom
  | Fk Lf c => VK c
  | _ => VAtom
  end.
Lemma viewOf_shape : forall e, viewOf e = if atom e then VAtom else shape e.
Proof. intros e. reflexivity. Qed.

Definition atomQ : Combination := Eval cbv -[equal] in to_tree
  (star "e" (Val equal @@ Ref "e" @@ Val 'I @@ Val 'K @@
            (Val equal @@ Ref "e" @@ Val 'fst @@ Val 'K @@
            (Val equal @@ Ref "e" @@ Val 'snd @@ Val 'K @@
            (Val equal @@ Ref "e" @@ Val m19.sucp @@ Val 'K @@ Val 'KI))))).
Lemma atomQ_ok : forall e, atomQ @ e ==> bt (atom e).
Proof.
  intros e. unfold atom.
  pose proof (equal_bt e 'I) as E1; sp2 E1. pose proof (equal_bt e 'fst) as E2; sp2 E2.
  pose proof (equal_bt e 'snd) as E3; sp2 E3. pose proof (equal_bt e m19.sucp) as E4; sp2 E4.
  rewrite !ceq_dec_eq.
  destruct (combination_eq_dec e 'I), (combination_eq_dec e 'fst), (combination_eq_dec e 'snd),
    (combination_eq_dec e m19.sucp); cbn [orb bt] in *; clash; detx; unfold atomQ; run.
Qed.
Local Opaque atomQ.

(** the recursor form, on Fk C2 (Fk X (Fk B2 g)) *)
Definition f3 (C2 X B2 g : Combination) : Combination :=
  match B2, g with
  | Fk Lf b, Fk Lf h => if ceq C2 'I then encV (VF3 X b h) else Lf
  | _, _ => Lf
  end.
Definition f3Q : Combination := Eval cbv -[eqF] in to_tree
  (star "a" (case3 (Ref "a") none "u" none "C2" "r"
    (case3 (Ref "r") none "u" none "X" "r2"
      (case3 (Ref "r2") none "u" none "B2" "g"
        (case3 (Ref "B2") none "u" none "B3" "b"
          (case3 (Ref "B3")
             (case3 (Ref "g") none "u" none "g1" "h"
               (case3 (Ref "g1")
                  (Val eqF @@ fk (Ref "C2") (Val 'I)
                     @@ fk (Val (Sm (Sm Lf))) (fk (Ref "X") (fk (Ref "b") (Ref "h"))) @@ Val Lf)
                "u" none "p" "q" none))
           "u" none "p" "q" none)))))).
Lemma f3Q_ok : forall C2 X B2 g, f3Q @ Fk C2 (Fk X (Fk B2 g)) ==> f3 C2 X B2 g.
Proof.
  intros C2 X B2 g. unfold f3.
  destruct B2 as [|u|B3 b]; [unfold f3Q; run|unfold f3Q; run|].
  destruct B3 as [|u|b1 b2]; [|unfold f3Q; run|unfold f3Q; run].
  destruct g as [|u|g1 h]; [unfold f3Q; run|unfold f3Q; run|].
  destruct g1 as [|u|g11 g12]; [|unfold f3Q; run|unfold f3Q; run].
  pose proof (eqF_ok C2 'I) as E.
  destruct (ceq C2 'I); cbn [bt encV] in *; unfold f3Q; run.
Qed.
Local Opaque f3Q.

(** the remaining shapes *)
Definition sh2 (C2 B2 g : Combination) : Combination :=
  if ceq C2 'pair then encV (VPr B2 g) else Lf.
Definition shapeQ : Combination := Eval cbv -[eqF f3Q] in to_tree
  (star "e" (case3 (Ref "e") none "u" none "A" "g"
    (case3 (Ref "A") (sm (Ref "g")) "B"
      (case3 (Ref "B") none "u" none "B1" "B2"
        (case3 (Ref "B1") (fk (Val Lf) (fk (Ref "B2") (Ref "g"))) "C"
          (case3 (Ref "C") none "u" none "C1" "C2"
            (case3 (Ref "C1")
               (Val eqF @@ fk (Ref "C2") (Val 'pair) @@ fk (Val (Sm Lf)) (fk (Ref "B2") (Ref "g")) @@ Val Lf)
             "D"
               (case3 (Ref "D") none "u" none "D1" "X"
                 (case3 (Ref "D1") (Val f3Q @@ fk (Ref "C2") (fk (Ref "X") (fk (Ref "B2") (Ref "g"))))
                  "u" none "p" "q" none))
             "p" "q" none))
         "p" "q" none))
     "p" "q" none))).

Lemma shapeQ_ok : forall e, shapeQ @ e ==> encV (shape e).
Proof.
  intros e.
  destruct e as [|u|A g]; [unfold shapeQ; run|unfold shapeQ; run|].
  destruct A as [|B|A1 A2]; [unfold shapeQ; run| |unfold shapeQ; run].
  destruct B as [|u|B1 B2]; [unfold shapeQ; run|unfold shapeQ; run|].
  destruct B1 as [|C|B11 B12]; [unfold shapeQ; run| |unfold shapeQ; run].
  destruct C as [|u|C1 C2]; [unfold shapeQ; run|unfold shapeQ; run|].
  destruct C1 as [|D|C11 C12].
  - pose proof (eqF_ok C2 'pair) as E. cbn [shape].
    destruct (ceq C2 'pair); cbn [bt encV] in *; unfold shapeQ; run.
  - destruct D as [|u|D1 X]; [unfold shapeQ; run|unfold shapeQ; run|].
    destruct D1 as [|u|d1 d2]; [|unfold shapeQ; run|unfold shapeQ; run].
    pose proof (f3Q_ok C2 X B2 g) as F.
    replace (encV (shape _)) with (f3 C2 X B2 g)
      by (unfold f3; destruct B2 as [|?|[|?|? ?] ?]; try reflexivity; destruct g as [|?|[|?|? ?] ?]; try reflexivity;
          cbn [shape]; destruct (ceq C2 'I); reflexivity).
    unfold shapeQ; run.
  - unfold shapeQ; run.
Qed.
Local Opaque shapeQ.

Definition viewQ : Combination := Eval cbv -[atomQ shapeQ] in to_tree
  (star "e" (Val atomQ @@ Ref "e" @@ Val Lf @@ (Val shapeQ @@ Ref "e"))).
Lemma viewQ_ok : forall e, viewQ @ e ==> encV (viewOf e).
Proof.
  intros e. rewrite viewOf_shape. pose proof (atomQ_ok e) as A. pose proof (shapeQ_ok e) as S.
  destruct (atom e); cbn [bt encV] in *; unfold viewQ; run.
Qed.
Local Opaque viewQ.

(** ** Fuel and nested options *)
Fixpoint ft (k : nat) : Combination := match k with 0 => Lf | S k => Sm (ft k) end.
Definition optO (o : option (option Combination)) : Combination :=
  match o with None => Lf | Some r => Sm (optL r) end.

(** ** Totality inference, split *)
Definition tAtom (s M : Combination) : option (option Combination) :=
  if ceq M 'I then Some (Some s) else
  if ceq M 'fst then Some (match s with Fk s1 _ => Some s1 | _ => None end) else
  if ceq M 'snd then Some (match s with Fk _ s2 => Some s2 | _ => None end) else
  if ceq M m19.sucp then Some (if ceq s sN then Some sN else None) else None.
Definition tK (c : Combination) : option Combination :=
  if ceq c zero then Some sN else if ceq c tt then Some sB else if ceq c ff then Some sB
  else if ceq c Lf then Some sU else None.
Definition tF3 (k : nat) (s X b h : Combination) : option Combination :=
  match s with
  | Fk x p =>
      match tinfS k p b with
      | Some s2 =>
          match recSort X x p s2 with
          | Some hs => match tinfS k hs h with Some s3 => if ceq s3 s2 then Some s2 else None | None => None end
          | None => None end
      | None => None end
  | _ => None end.
Definition tView (k : nat) (s M : Combination) : option Combination :=
  match viewOf M with
  | VK c => tK c
  | VPr f g => match tinfS k s f, tinfS k s g with Some s1, Some s2 => Some (Fk s1 s2) | _, _ => None end
  | VComp f g => match tinfS k s g with Some s1 => tinfS k s1 f | None => None end
  | VF3 X b h => tF3 k s X b h
  | VAtom => None
  end.
Lemma tinfS_S : forall k s M, tinfS (S k) s M = match tAtom s M with Some r => r | None => tView k s M end.
Proof.
  intros k s M. cbn [tinfS]. unfold tAtom, tView, tK, tF3.
  destruct (ceq M 'I); [reflexivity|]. destruct (ceq M 'fst); [reflexivity|].
  destruct (ceq M 'snd); [reflexivity|]. destruct (ceq M m19.sucp); reflexivity.
Qed.

Definition tAtomQ : Combination := Eval cbv -[eqF] in to_tree
  (star "a" (case3 (Ref "a") none "u" none "s" "M"
    (Val eqF @@ fk (Ref "M") (Val 'I) @@ sm (sm (Ref "s")) @@
    (Val eqF @@ fk (Ref "M") (Val 'fst) @@ sm (case3 (Ref "s") none "u" none "s1" "s2" (sm (Ref "s1"))) @@
    (Val eqF @@ fk (Ref "M") (Val 'snd) @@ sm (case3 (Ref "s") none "u" none "s1" "s2" (sm (Ref "s2"))) @@
    (Val eqF @@ fk (Ref "M") (Val m19.sucp) @@ sm (Val eqF @@ fk (Ref "s") (Val sN) @@ sm (Val sN) @@ Val Lf) @@
     Val Lf)))))).
Lemma tAtomQ_ok : forall s M, tAtomQ @ Fk s M ==> optO (tAtom s M).
Proof.
  intros s M. unfold tAtom.
  pose proof (eqF_ok M 'I). pose proof (eqF_ok M 'fst). pose proof (eqF_ok M 'snd).
  pose proof (eqF_ok M m19.sucp).
  pose proof (eqF_ok s sN).
  destruct (ceq M 'I), (ceq M 'fst), (ceq M 'snd), (ceq M m19.sucp), (ceq s sN);
    cbn [bt optO optL] in *; destruct s as [|u|s1 s2]; unfold tAtomQ; run.
Qed.
Local Opaque tAtomQ.

Definition tKQ : Combination := Eval cbv -[eqF] in to_tree
  (star "c" (Val eqF @@ fk (Ref "c") (Val zero) @@ sm (Val sN) @@
            (Val eqF @@ fk (Ref "c") (Val tt) @@ sm (Val sB) @@
            (Val eqF @@ fk (Ref "c") (Val ff) @@ sm (Val sB) @@
            (Val eqF @@ fk (Ref "c") (Val Lf) @@ sm (Val sU) @@ Val Lf))))).
Lemma tKQ_ok : forall c, tKQ @ c ==> optL (tK c).
Proof.
  intros c. unfold tK.
  pose proof (eqF_ok c zero). pose proof (eqF_ok c tt). pose proof (eqF_ok c ff).
  pose proof (eqF_ok c Lf).
  destruct (ceq c zero), (ceq c tt), (ceq c ff), (ceq c Lf); cbn [bt optL] in *; unfold tKQ; run.
Qed.
Local Opaque tKQ.

Definition recSortQ : Combination := Eval cbv -[eqF RN BC] in to_tree
  (star "a" (case3 (Ref "a") none "u" none "X" "r" (case3 (Ref "r") none "u" none "x" "r2"
    (case3 (Ref "r2") none "u" none "p" "s2"
    (Val eqF @@ fk (Ref "X") (Val RN) @@ (Val eqF @@ fk (Ref "x") (Val sN) @@ sm (fk (fk (Val sN) (Ref "p")) (Ref "s2")) @@ Val Lf) @@
    (Val eqF @@ fk (Ref "X") (Val BC) @@ (Val eqF @@ fk (Ref "x") (Val sB) @@ sm (Ref "p") @@ Val Lf) @@ Val Lf)))))).
Lemma recSortQ_ok : forall X x p s2, recSortQ @ Fk X (Fk x (Fk p s2)) ==> optL (recSort X x p s2).
Proof.
  intros X x p s2. unfold recSort.
  pose proof (eqF_ok X RN). pose proof (eqF_ok X BC).
  pose proof (eqF_ok x sN). pose proof (eqF_ok x sB).
  destruct (ceq X RN), (ceq X BC), (ceq x sN), (ceq x sB); cbn [bt optL] in *; unfold recSortQ; run.
Qed.
Local Opaque recSortQ.

(** the recursor case, given the level-k program self *)
Definition tF3T : Combination := Eval cbv -[eqF recSortQ] in to_tree
  (star "a" (case3 (Ref "a") none "u" none "self" "r0" (case3 (Ref "r0") none "u" none "kf" "r1"
    (case3 (Ref "r1") none "u" none "s" "r2" (case3 (Ref "r2") none "u" none "X" "r3"
    (case3 (Ref "r3") none "u" none "b" "h"
    (case3 (Ref "s") none "u" none "x" "p"
      (case3 (Ref "self" @@ fk (Ref "kf") (fk (Ref "p") (Ref "b"))) none "s2"
        (case3 (Val recSortQ @@ fk (Ref "X") (fk (Ref "x") (fk (Ref "p") (Ref "s2")))) none "hs"
          (case3 (Ref "self" @@ fk (Ref "kf") (fk (Ref "hs") (Ref "h"))) none "s3"
             (Val eqF @@ fk (Ref "s3") (Ref "s2") @@ sm (Ref "s2") @@ Val Lf) "p1" "q1" none)
         "p1" "q1" none)
       "p1" "q1" none)))))))).
Lemma tF3T_ok : forall self k s X b h,
  (forall s M, self @ Fk (ft k) (Fk s M) ==> optL (tinfS k s M)) ->
  tF3T @ Fk self (Fk (ft k) (Fk s (Fk X (Fk b h)))) ==> optL (tF3 k s X b h).
Proof.
  intros self k s X b h Hs. unfold tF3.
  destruct s as [|u|x p]; [unfold tF3T; run|unfold tF3T; run|].
  pose proof (Hs p b) as H1. destruct (tinfS k p b) as [s2|]; cbn [optL] in H1; [|unfold tF3T; run].
  pose proof (recSortQ_ok X x p s2) as H2. destruct (recSort X x p s2) as [hs|]; cbn [optL] in H2; [|unfold tF3T; run].
  pose proof (Hs hs h) as H3. destruct (tinfS k hs h) as [s3|]; cbn [optL] in H3; [|unfold tF3T; run].
  pose proof (eqF_ok s3 s2) as H4. destruct (ceq s3 s2); cbn [bt optL] in *; unfold tF3T; run.
Qed.
Local Opaque tF3T.

(** the view cases, given self *)
Definition tViewT : Combination := Eval cbv -[viewQ tKQ tF3T] in to_tree
  (star "a" (case3 (Ref "a") none "u" none "self" "r0" (case3 (Ref "r0") none "u" none "kf" "r1"
    (case3 (Ref "r1") none "u" none "s" "M"
    (case3 (Val viewQ @@ Ref "M") none "c" (Val tKQ @@ Ref "c") "t" "r"
      (case3 (Ref "t")
         (case3 (Ref "r") none "u" none "f" "g"
            (case3 (Ref "self" @@ fk (Ref "kf") (fk (Ref "s") (Ref "g"))) none "s1"
               (Ref "self" @@ fk (Ref "kf") (fk (Ref "s1") (Ref "f"))) "p" "q" none))
       "t2"
         (case3 (Ref "t2")
            (case3 (Ref "r") none "u" none "f" "g"
               (case3 (Ref "self" @@ fk (Ref "kf") (fk (Ref "s") (Ref "f"))) none "s1"
                  (case3 (Ref "self" @@ fk (Ref "kf") (fk (Ref "s") (Ref "g"))) none "s2"
                     (sm (fk (Ref "s1") (Ref "s2"))) "p" "q" none)
                "p" "q" none))
          "t3"
            (case3 (Ref "r") none "u" none "X" "r2" (case3 (Ref "r2") none "u" none "b" "h"
               (Val tF3T @@ fk (Ref "self") (fk (Ref "kf") (fk (Ref "s") (fk (Ref "X") (fk (Ref "b") (Ref "h"))))))))
          "p" "q" none)
       "p" "q" none)))))).
Lemma tViewT_ok : forall self k s M,
  (forall s M, self @ Fk (ft k) (Fk s M) ==> optL (tinfS k s M)) ->
  tViewT @ Fk self (Fk (ft k) (Fk s M)) ==> optL (tView k s M).
Proof.
  intros self k s M Hs. unfold tView. pose proof (viewQ_ok M) as V.
  destruct (viewOf M) as [f g|f g|X b h|c|]; cbn [encV] in V.
  - pose proof (Hs s g) as H1. destruct (tinfS k s g) as [s1|]; cbn [optL] in *; [|unfold tViewT; run].
    pose proof (Hs s1 f) as H2. unfold tViewT; run.
  - pose proof (Hs s f) as H1. pose proof (Hs s g) as H2.
    destruct (tinfS k s f) as [s1|], (tinfS k s g) as [s2|]; cbn [optL] in *; unfold tViewT; run.
  - pose proof (tF3T_ok self k s X b h Hs) as H1. unfold tViewT; run.
  - pose proof (tKQ_ok c). unfold tViewT; run.
  - unfold tViewT; run.
Qed.
Local Opaque tViewT.

Definition tinf_body : Combination := Eval cbv -[tAtomQ tViewT] in to_tree
  (star "self" (star "a" (case3 (Ref "a") none "u" none "kf" "r"
    (case3 (Ref "kf") none "k"
      (case3 (Ref "r") none "u" none "s" "M"
        (case3 (Val tAtomQ @@ fk (Ref "s") (Ref "M"))
           (Val tViewT @@ fk (Ref "self") (fk (Ref "k") (fk (Ref "s") (Ref "M"))))
         "res" (Ref "res") "p" "q" none))
     "p" "q" none)))).
Definition tinfQ : Combination := Z tinf_body.
Theorem tinfQ_ok : forall k s M, tinfQ @ Fk (ft k) (Fk s M) ==> optL (tinfS k s M).
Proof.
  induction k as [|k IH]; intros s M; apply Z_unfold; fold tinfQ.
  - cbn [tinfS optL ft]. unfold tinf_body; run.
  - rewrite tinfS_S. pose proof (tAtomQ_ok s M) as A.
    destruct (tAtom s M) as [r|]; cbn [optO] in A.
    + cbn [ft]. unfold tinf_body; run.
    + pose proof (tViewT_ok tinfQ k s M IH) as V. cbn [ft]. unfold tinf_body; run.
Qed.
Local Opaque tinfQ.

(** ** The normaliser: one program for nf, redex, redex1, recstep, by mode *)
Definition nfM : Combination := Lf.
Definition rxM : Combination := Sm Lf.
Definition r1M : Combination := Sm (Sm Lf).
Definition rsM : Combination := Sm (Sm (Sm Lf)).

(* term builders *)
Definition compT (f g : Term) : Term := fk (sm (fk (Val Lf) f)) g.
Definition prT (f g : Term) : Term := fk (sm (fk (sm (fk (Val Lf) (Val 'pair))) f)) g.
Definition form3T (X b h : Term) : Term :=
  fk (sm (fk (sm (fk (sm (fk (Val Lf) X)) (Val 'I))) (fk (Val Lf) b))) (fk (Val Lf) h).
Definition call (md : Combination) (args : Term) : Term :=
  Ref "self" @@ fk (Val md) (fk (Ref "k") (fk (Ref "tf") args)).
Definition tinfT (s M : Term) : Term := Val tinfQ @@ fk (Ref "tf") (fk s M).

(* the four level-k facts about a program self *)
Definition lvl (self : Combination) (T k : nat) : Prop :=
  (forall s e, self @ Fk nfM (Fk (ft k) (Fk (ft T) (Fk s e))) ==> nf T k s e) /\
  (forall s e, self @ Fk rxM (Fk (ft k) (Fk (ft T) (Fk s e))) ==> optL (redex T k s e)) /\
  (forall s e, self @ Fk r1M (Fk (ft k) (Fk (ft T) (Fk s e))) ==> optL (redex1 T k s e)) /\
  (forall s X b0 h a Q, self @ Fk rsM (Fk (ft k) (Fk (ft T) (Fk s (Fk X (Fk b0 (Fk h (Fk a Q))))))) ==>
     optL (recstep T k s X b0 h a Q)).

(** *** nf at S k *)
Definition nfE1 (T k : nat) (s e : Combination) : Combination :=
  match viewOf e with
  | VComp f g => let g' := nf T k s g in
      match tinfS T s g' with Some s1 => comp (nf T k s1 f) g' | None => comp f g' end
  | VPr f g => pr (nf T k s f) (nf T k s g)
  | _ => e
  end.
Lemma nf_S : forall T k s e, nf T (S k) s e =
  let e1 := nfE1 T k s e in match redex T k s e1 with Some e2 => nf T k s e2 | None => e1 end.
Proof. reflexivity. Qed.

Definition unpack4 (body : Term) : Term :=
  star "a" (case3 (Ref "a") none "u" none "self" "r0" (case3 (Ref "r0") none "u" none "k" "r1"
    (case3 (Ref "r1") none "u" none "tf" "r2" (case3 (Ref "r2") none "u" none "s" "e" body)))).

Definition e1Q : Combination := Eval cbv -[viewQ tinfQ] in to_tree (unpack4
  (case3 (Val viewQ @@ Ref "e") (Ref "e") "c" (Ref "e") "t" "r"
    (case3 (Ref "t")
       (case3 (Ref "r") none "u" none "f" "g"
          (star "g2" (case3 (tinfT (Ref "s") (Ref "g2")) (compT (Ref "f") (Ref "g2"))
              "s1" (compT (call nfM (fk (Ref "s1") (Ref "f"))) (Ref "g2")) "p" "q" none)
           @@ call nfM (fk (Ref "s") (Ref "g"))))
     "t2" (case3 (Ref "t2")
             (case3 (Ref "r") none "u" none "f" "g"
               (prT (call nfM (fk (Ref "s") (Ref "f"))) (call nfM (fk (Ref "s") (Ref "g")))))
           "t3" (Ref "e") "p" "q" none)
     "p" "q" none))).
Lemma e1Q_ok : forall self T k s e, lvl self T k ->
  e1Q @ Fk self (Fk (ft k) (Fk (ft T) (Fk s e))) ==> nfE1 T k s e.
Proof.
  intros self T k s e (Hn & _ & _ & _). unfold nfE1. pose proof (viewQ_ok e) as V.
  destruct (viewOf e) as [f g|f g|X b h|c|] eqn:Ee; cbn [encV] in V.
  - pose proof (Hn s g) as H1. cbv zeta. pose proof (tinfQ_ok T s (nf T k s g)) as H2.
    destruct (tinfS T s (nf T k s g)) as [s1|]; cbn [optL] in H2.
    + pose proof (Hn s1 f) as H3. apply viewOf_comp in Ee; subst e. unfold e1Q; run.
    + apply viewOf_comp in Ee; subst e. unfold e1Q; run.
  - pose proof (Hn s f) as H1; pose proof (Hn s g) as H2. apply viewOf_pr in Ee; subst e. unfold e1Q; run.
  - unfold e1Q; run.
  - unfold e1Q; run.
  - unfold e1Q; run.
Qed.
Local Opaque e1Q.

Definition nfS : Combination := Eval cbv -[e1Q] in to_tree (unpack4
  ((star "e1" (case3 (call rxM (fk (Ref "s") (Ref "e1"))) (Ref "e1") "e2" (call nfM (fk (Ref "s") (Ref "e2"))) "p" "q" none))
   @@ (Val e1Q @@ fk (Ref "self") (fk (Ref "k") (fk (Ref "tf") (fk (Ref "s") (Ref "e"))))))).
Lemma nfS_ok : forall self T k s e, lvl self T k ->
  nfS @ Fk self (Fk (ft k) (Fk (ft T) (Fk s e))) ==> nf T (S k) s e.
Proof.
  intros self T k s e L. rewrite nf_S. cbv zeta. pose proof (e1Q_ok self T k s e L) as H1.
  destruct L as (Hn & Hr & _ & _). pose proof (Hr s (nfE1 T k s e)) as H2.
  destruct (redex T k s (nfE1 T k s e)) as [e2|]; cbn [optL] in H2.
  - pose proof (Hn s e2) as H3. unfold nfS; run.
  - unfold nfS; run.
Qed.
Local Opaque nfS.

(** *** redex at S k *)
Lemma redex_S : forall T k s e, redex T (S k) s e =
  match tinfS T s e with
  | Some sU' => if ceq sU' sU && negb (ceq e ('K1 Lf)) then Some ('K1 Lf) else redex1 T k s e
  | None => redex1 T k s e
  end.
Proof. reflexivity. Qed.
Definition redexS : Combination := Eval cbv -[tinfQ eqF] in to_tree (unpack4
  (case3 (tinfT (Ref "s") (Ref "e")) (call r1M (fk (Ref "s") (Ref "e")))
    "su" (case3 (Val eqF @@ fk (Ref "su") (Val sU) @@ (Val eqF @@ fk (Ref "e") (Val ('K1 Lf)) @@ Val (Sm Lf) @@ Val Lf) @@ Val (Sm Lf))
            (sm (Val ('K1 Lf))) "u" (call r1M (fk (Ref "s") (Ref "e"))) "p" "q" none)
    "p" "q" none)).
Lemma redexS_ok : forall self T k s e, lvl self T k ->
  redexS @ Fk self (Fk (ft k) (Fk (ft T) (Fk s e))) ==> optL (redex T (S k) s e).
Proof.
  intros self T k s e (_ & _ & Hr1 & _). rewrite redex_S. pose proof (tinfQ_ok T s e) as H1.
  pose proof (Hr1 s e) as H2.
  destruct (tinfS T s e) as [su|]; cbn [optL] in H1; [|unfold redexS; run].
  pose proof (eqF_ok su sU) as E1. pose proof (eqF_ok e ('K1 Lf)) as E2.
  destruct (ceq su sU), (ceq e ('K1 Lf)); cbn [bt andb negb optL] in *; unfold redexS; run.
Qed.
Local Opaque redexS.

(** *** redex1 at S k *)
Definition r1Pr (T : nat) (s a b : Combination) : option Combination :=
  match viewOf a, viewOf b with
  | VComp fa M, VComp sb M' =>
      if ceq fa 'fst && ceq sb 'snd && ceq M M' then
        match tinfS T s M with Some (Fk _ _) => Some M | _ => None end
      else None
  | _, _ => None
  end.
Definition r1G (T k : nat) (s f g : Combination) : option Combination :=
  match viewOf g with
  | VPr a b =>
      if ceq f 'fst then option_map (fun _ => a) (tinfS T s b) else
      if ceq f 'snd then option_map (fun _ => b) (tinfS T s a) else
      match viewOf f with
      | VF3 X b0 h => recstep T k s X b0 h a b
      | _ => None end
  | _ => None
  end.
Definition r1Comp (T k : nat) (s f g : Combination) : option Combination :=
  if ceq f 'I then Some g else
  if ceq g 'I then Some f else
  match viewOf f with
  | VComp f1 f2 => Some (comp f1 (comp f2 g))
  | VPr f1 f2 => Some (pr (comp f1 g) (comp f2 g))
  | VK c => match tinfS T s g with Some _ => Some ('K1 c) | None => None end
  | _ => r1G T k s f g
  end.
Lemma redex1_S : forall T k s e, redex1 T (S k) s e =
  match viewOf e with
  | VComp f g => r1Comp T k s f g
  | VPr a b => r1Pr T s a b
  | _ => None
  end.
Proof.
  intros T k s e. cbn [redex1]. destruct (viewOf e); reflexivity.
Qed.

Definition r1PQ : Combination := Eval cbv -[viewQ tinfQ eqF] in to_tree
  (star "a0" (case3 (Ref "a0") none "u" none "tf" "r" (case3 (Ref "r") none "u" none "s" "r2"
    (case3 (Ref "r2") none "u" none "a" "b"
    (case3 (Val viewQ @@ Ref "a") none "u" none "t" "ra" (case3 (Ref "t")
      (case3 (Ref "ra") none "u" none "fa" "M"
        (case3 (Val viewQ @@ Ref "b") none "u" none "t2" "rb" (case3 (Ref "t2")
          (case3 (Ref "rb") none "u" none "sb" "M2"
            (case3 (Val eqF @@ fk (Ref "fa") (Val 'fst) @@ (Val eqF @@ fk (Ref "sb") (Val 'snd)
                       @@ (Val eqF @@ fk (Ref "M") (Ref "M2") @@ Val Lf @@ Val (Sm Lf)) @@ Val (Sm Lf)) @@ Val (Sm Lf))
               (case3 (tinfT (Ref "s") (Ref "M")) none "x"
                  (case3 (Ref "x") none "u" none "x1" "x2" (sm (Ref "M"))) "p" "q" none)
             "u" none "p" "q" none))
          "u" none "p" "q" none)))
      "u" none "p" "q" none)))))).
Lemma r1PQ_ok : forall T s a b, r1PQ @ Fk (ft T) (Fk s (Fk a b)) ==> optL (r1Pr T s a b).
Proof.
  intros T s a b. unfold r1Pr. pose proof (viewQ_ok a) as Va. pose proof (viewQ_ok b) as Vb.
  destruct (viewOf a) as [fa M|? ?|? ? ?|?|]; cbn [encV] in Va; try (unfold r1PQ; run; fail).
  destruct (viewOf b) as [sb M2|? ?|? ? ?|?|]; cbn [encV] in Vb; try (unfold r1PQ; run; fail).
  pose proof (eqF_ok fa 'fst). pose proof (eqF_ok sb 'snd). pose proof (eqF_ok M M2).
  pose proof (tinfQ_ok T s M) as Ht.
  destruct (ceq fa 'fst), (ceq sb 'snd), (ceq M M2); cbn [bt andb optL] in *; try (unfold r1PQ; run; fail).
  destruct (tinfS T s M) as [[|?|x1 x2]|]; cbn [optL] in *; unfold r1PQ; run.
Qed.
Local Opaque r1PQ.

Definition unpackFG (body : Term) : Term :=
  star "a" (case3 (Ref "a") none "u" none "self" "r0" (case3 (Ref "r0") none "u" none "k" "r1"
    (case3 (Ref "r1") none "u" none "tf" "r2" (case3 (Ref "r2") none "u" none "s" "r3"
    (case3 (Ref "r3") none "u" none "f" "g" body))))).
Definition sel (t : Term) : Term := Val eqF @@ t @@ Val Lf @@ Val (Sm Lf).   (* Lf when equal *)

(* the last resort of r1Comp: view f is VF3 (recursor) *)
Definition r1G3Q : Combination := Eval cbv -[viewQ] in to_tree
  (star "a" (case3 (Ref "a") none "u" none "self" "r0" (case3 (Ref "r0") none "u" none "k" "r1"
    (case3 (Ref "r1") none "u" none "tf" "r2" (case3 (Ref "r2") none "u" none "s" "r3"
    (case3 (Ref "r3") none "u" none "f" "r4" (case3 (Ref "r4") none "u" none "a1" "b1"
    (case3 (Val viewQ @@ Ref "f") none "u" none "t" "r"
      (case3 (Ref "t") none "t2" (case3 (Ref "t2") none "t3"
         (case3 (Ref "r") none "u" none "X" "r5" (case3 (Ref "r5") none "u" none "b0" "h"
            (call rsM (fk (Ref "s") (fk (Ref "X") (fk (Ref "b0") (fk (Ref "h") (fk (Ref "a1") (Ref "b1")))))))))
         "p" "q" none) "p" "q" none))))))))).
Lemma r1G3Q_ok : forall self T k s f a b, lvl self T k ->
  r1G3Q @ Fk self (Fk (ft k) (Fk (ft T) (Fk s (Fk f (Fk a b))))) ==>
    optL (match viewOf f with VF3 X b0 h => recstep T k s X b0 h a b | _ => None end).
Proof.
  intros self T k s f a b (_ & _ & _ & Hs). pose proof (viewQ_ok f) as V.
  destruct (viewOf f) as [? ?|? ?|X b0 h|?|]; cbn [encV optL] in *; try (unfold r1G3Q; run; fail).
  pose proof (Hs s X b0 h a b). unfold r1G3Q; run.
Qed.
Local Opaque r1G3Q.

Definition r1GQ : Combination := Eval cbv -[viewQ tinfQ eqF r1G3Q] in to_tree (unpackFG
  (case3 (Val viewQ @@ Ref "g") none "u" none "t" "r"
    (case3 (Ref "t") none "t2" (case3 (Ref "t2")
      (case3 (Ref "r") none "u" none "a1" "b1"
        (case3 (sel (fk (Ref "f") (Val 'fst)))
           (case3 (tinfT (Ref "s") (Ref "b1")) none "x" (sm (Ref "a1")) "p" "q" none)
         "u" (case3 (sel (fk (Ref "f") (Val 'snd)))
                (case3 (tinfT (Ref "s") (Ref "a1")) none "x" (sm (Ref "b1")) "p" "q" none)
              "u" (Val r1G3Q @@ fk (Ref "self") (fk (Ref "k") (fk (Ref "tf") (fk (Ref "s") (fk (Ref "f") (fk (Ref "a1") (Ref "b1")))))))
              "p" "q" none)
         "p" "q" none))
      "t3" none "p" "q" none) "p" "q" none))).
Lemma r1GQ_ok : forall self T k s f g, lvl self T k ->
  r1GQ @ Fk self (Fk (ft k) (Fk (ft T) (Fk s (Fk f g)))) ==> optL (r1G T k s f g).
Proof.
  intros self T k s f g L. unfold r1G. pose proof (viewQ_ok g) as V.
  destruct (viewOf g) as [? ?|a b|? ? ?|?|]; cbn [encV optL] in *; try (unfold r1GQ; run; fail).
  pose proof (eqF_ok f 'fst) as E1. pose proof (eqF_ok f 'snd) as E2.
  pose proof (tinfQ_ok T s b) as T1. pose proof (tinfQ_ok T s a) as T2.
  pose proof (r1G3Q_ok self T k s f a b L) as G.
  destruct (ceq f 'fst); cbn [bt] in E1.
  - destruct (tinfS T s b); cbn [optL option_map] in *; unfold r1GQ, sel; run.
  - destruct (ceq f 'snd); cbn [bt] in E2.
    + destruct (tinfS T s a); cbn [optL option_map] in *; unfold r1GQ, sel; run.
    + unfold r1GQ, sel; run.
Qed.
Local Opaque r1GQ.

Definition r1CQ : Combination := Eval cbv -[viewQ tinfQ eqF r1GQ] in to_tree (unpackFG
  (case3 (sel (fk (Ref "f") (Val 'I))) (sm (Ref "g"))
   "u" (case3 (sel (fk (Ref "g") (Val 'I))) (sm (Ref "f"))
   "u" (case3 (Val viewQ @@ Ref "f") (Val r1GQ @@ Ref "a")
         "c" (case3 (tinfT (Ref "s") (Ref "g")) none "x" (sm (fk (Val Lf) (Ref "c"))) "p" "q" none)
         "t" "r" (case3 (Ref "r") none "u" none "f1" "f2"
            (case3 (Ref "t") (sm (compT (Ref "f1") (compT (Ref "f2") (Ref "g"))))
               "t2" (case3 (Ref "t2") (sm (prT (compT (Ref "f1") (Ref "g")) (compT (Ref "f2") (Ref "g"))))
                       "t3" (Val r1GQ @@ Ref "a") "p" "q" none)
               "p" "q" none)))
   "p" "q" none) "p" "q" none)).
Lemma r1CQ_ok : forall self T k s f g, lvl self T k ->
  r1CQ @ Fk self (Fk (ft k) (Fk (ft T) (Fk s (Fk f g)))) ==> optL (r1Comp T k s f g).
Proof.
  intros self T k s f g L. unfold r1Comp.
  pose proof (eqF_ok f 'I) as E1. pose proof (eqF_ok g 'I) as E2.
  destruct (ceq f 'I); cbn [bt optL] in E1 |- *; [unfold r1CQ, sel; run|].
  destruct (ceq g 'I); cbn [bt optL] in E2 |- *; [unfold r1CQ, sel; run|].
  pose proof (viewQ_ok f) as V. pose proof (r1GQ_ok self T k s f g L) as G.
  destruct (viewOf f) as [f1 f2|f1 f2|X b0 h|c|]; cbn [encV optL] in *.
  - apply viewOf_comp in V || idtac. unfold r1CQ, sel; run.
  - unfold r1CQ, sel; run.
  - unfold r1CQ, sel; run.
  - pose proof (tinfQ_ok T s g) as T1. destruct (tinfS T s g); cbn [optL] in *; unfold r1CQ, sel; run.
  - unfold r1CQ, sel; run.
Qed.
Local Opaque r1CQ.

Definition redex1S : Combination := Eval cbv -[viewQ r1CQ r1PQ] in to_tree (unpack4
  (case3 (Val viewQ @@ Ref "e") none "u" none "t" "r"
    (case3 (Ref "t")
       (Val r1CQ @@ fk (Ref "self") (fk (Ref "k") (fk (Ref "tf") (fk (Ref "s") (Ref "r")))))
     "t2" (case3 (Ref "t2") (Val r1PQ @@ fk (Ref "tf") (fk (Ref "s") (Ref "r"))) "t3" none "p" "q" none)
     "p" "q" none))).
Lemma redex1S_ok : forall self T k s e, lvl self T k ->
  redex1S @ Fk self (Fk (ft k) (Fk (ft T) (Fk s e))) ==> optL (redex1 T (S k) s e).
Proof.
  intros self T k s e L. rewrite redex1_S. pose proof (viewQ_ok e) as V.
  destruct (viewOf e) as [f g|a b|? ? ?|?|]; cbn [encV optL] in *; try (unfold redex1S; run; fail).
  - pose proof (r1CQ_ok self T k s f g L). unfold redex1S; run.
  - pose proof (r1PQ_ok T s a b). unfold redex1S; run.
Qed.
Local Opaque redex1S.

