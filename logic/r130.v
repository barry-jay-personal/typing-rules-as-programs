(** * r130 (2026-12-06): semantic_equal as a tree program, part 3:
    the search of r127 (eqb, induction on numbers, boolean case,
    the passage through x |-> x * ()), on top of the normaliser NQ of r129.
    Every program takes one fork whose first two components are the fuels
    (normalisation kt = ft Kf, totality inference tf = ft T).  The final
    theorem: semantic_equalQ computes semantic_equal (r127), so it is sound. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions booleans department.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46.
From Reflect Require Import r1 r92 r97 r98 r99 r101 r102 r103 r127 r128 r129.
Open Scope string_scope.

Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].
Local Opaque get_l get_r equal eqF viewQ tinfQ NQ RN BC.

(* unpack a fork named a into x and r *)
Definition un (a x r : string) (body : Term) : Term := case3 (Ref a) none "u" none x r body.
Definition fls : Term := Val 'KI.

(** ** Normal forms *)
Definition nfQ : Combination := Eval cbv -[NQ] in to_tree
  (star "a" (Val NQ @@ fk (Val nfM) (Ref "a"))).
Lemma nfQ_ok : forall T K s e, nfQ @ Fk (ft K) (Fk (ft T) (Fk s e)) ==> nf T K s e.
Proof. intros. pose proof (NQ_nf T K s e). unfold nfQ; run. Qed.
Local Opaque nfQ.

Definition nfT (s e : Term) : Term := Val nfQ @@ fk (Ref "kt") (fk (Ref "tf") (fk s e)).
Definition eqbT (s f g : Term) : Term := Val eqF @@ fk (nfT s f) (nfT s g).

Local Ltac eqfacts T K s f g :=
  pose proof (nfQ_ok T K s f); pose proof (nfQ_ok T K s g);
  pose proof (eqF_ok (nf T K s f) (nf T K s g)).

(** ** Induction on numbers, boolean case: input kt tf p f g h *)
Definition indNQ : Combination := Eval cbv -[eqF nfQ] in to_tree
  (star "a" (un "a" "kt" "r1" (un "r1" "tf" "r2" (un "r2" "p" "r3" (un "r3" "f" "r4" (un "r4" "g" "h"
    (andB (andB (eqbT (Ref "p") (compT (Ref "f") (Val (at0 zero))) (compT (Ref "g") (Val (at0 zero))))
                (Val eqF @@ fk (nfT (fk (Val sN) (Ref "p")) (compT (Ref "f") (Val stepNm)))
                               (nfT (fk (Val sN) (Ref "p")) (compT (Ref "h") (prT (Val 'I) (Ref "f"))))))
          (Val eqF @@ fk (nfT (fk (Val sN) (Ref "p")) (compT (Ref "g") (Val stepNm)))
                         (nfT (fk (Val sN) (Ref "p")) (compT (Ref "h") (prT (Val 'I) (Ref "g")))))))))))).
Lemma indNQ_ok : forall T K p f g h,
  indNQ @ Fk (ft K) (Fk (ft T) (Fk p (Fk f (Fk g h)))) ==> bt (indN_ok T K p f g h).
Proof.
  intros. unfold indN_ok, stepN_ok, r127.eqb, nfs.
  eqfacts T K p (comp f (at0 zero)) (comp g (at0 zero)).
  eqfacts T K (Fk sN p) (comp f stepNm) (comp h (withI f)).
  eqfacts T K (Fk sN p) (comp g stepNm) (comp h (withI g)).
  destruct (ceq (nf T K p (comp f (at0 zero))) (nf T K p (comp g (at0 zero)))),
           (ceq (nf T K (Fk sN p) (comp f stepNm)) (nf T K (Fk sN p) (comp h (withI f)))),
           (ceq (nf T K (Fk sN p) (comp g stepNm)) (nf T K (Fk sN p) (comp h (withI g))));
    cbn [bt andb] in *; unfold indNQ, andB; run.
Qed.
Local Opaque indNQ.

(* input kt tf p f g *)
Definition bcaseQ : Combination := Eval cbv -[eqF nfQ] in to_tree
  (star "a" (un "a" "kt" "r1" (un "r1" "tf" "r2" (un "r2" "p" "r3" (un "r3" "f" "g"
    (andB (eqbT (Ref "p") (compT (Ref "f") (Val (at0 tt))) (compT (Ref "g") (Val (at0 tt))))
          (eqbT (Ref "p") (compT (Ref "f") (Val (at0 ff))) (compT (Ref "g") (Val (at0 ff)))))))))).
Lemma bcaseQ_ok : forall T K p f g,
  bcaseQ @ Fk (ft K) (Fk (ft T) (Fk p (Fk f g))) ==> bt (bcase_ok T K p f g).
Proof.
  intros. unfold bcase_ok, r127.eqb, nfs.
  eqfacts T K p (comp f (at0 tt)) (comp g (at0 tt)).
  eqfacts T K p (comp f (at0 ff)) (comp g (at0 ff)).
  destruct (ceq (nf T K p (comp f (at0 tt))) (nf T K p (comp g (at0 tt)))),
           (ceq (nf T K p (comp f (at0 ff))) (nf T K p (comp g (at0 ff))));
    cbn [bt andb] in *; unfold bcaseQ, andB; run.
Qed.
Local Opaque bcaseQ.

(** ** Search for a recursion: existsb over recs, as a direct recursion *)
Fixpoint exR (n : nat) (q : Combination * Combination * Combination -> bool) (e : Combination) : bool :=
  match n with 0 => false | S n =>
  match viewOf e with
  | VF3 X b h => q (X, b, h) || exR n q b || exR n q h
  | VComp f g | VPr f g => exR n q f || exR n q g
  | _ => false
  end end.
Lemma existsb_recs : forall q n e, existsb q (recs n e) = exR n q e.
Proof.
  intros q n. induction n as [|n IH]; intros e; [reflexivity|]. cbn [recs exR].
  destruct (viewOf e); cbn [existsb]; rewrite ?existsb_app, ?IH; try reflexivity.
  rewrite orb_assoc. reflexivity.
Qed.

(* input P env n e; P @ Fk env (Fk X (Fk b h)) decides q (X, b, h) *)
Definition exR_body : Combination := Eval cbv -[viewQ] in to_tree
  (star "self" (star "a" (un "a" "P" "r1" (un "r1" "env" "r2" (un "r2" "n" "e"
    (case3 (Ref "n") fls "n1"
      (case3 (Val viewQ @@ Ref "e") fls "c" fls "tag" "rest"
        (case3 (Ref "tag")
           (un "rest" "f" "g" (orB (Ref "self" @@ fk (Ref "P") (fk (Ref "env") (fk (Ref "n1") (Ref "f"))))
                                   (Ref "self" @@ fk (Ref "P") (fk (Ref "env") (fk (Ref "n1") (Ref "g"))))))
         "t1" (case3 (Ref "t1")
           (un "rest" "f" "g" (orB (Ref "self" @@ fk (Ref "P") (fk (Ref "env") (fk (Ref "n1") (Ref "f"))))
                                   (Ref "self" @@ fk (Ref "P") (fk (Ref "env") (fk (Ref "n1") (Ref "g"))))))
           "t2" (un "rest" "X" "r3" (un "r3" "b" "h"
                  (orB (orB (Ref "P" @@ fk (Ref "env") (fk (Ref "X") (fk (Ref "b") (Ref "h"))))
                            (Ref "self" @@ fk (Ref "P") (fk (Ref "env") (fk (Ref "n1") (Ref "b")))))
                       (Ref "self" @@ fk (Ref "P") (fk (Ref "env") (fk (Ref "n1") (Ref "h")))))))
           "p" "q" fls)
         "p" "q" fls))
      "p" "q" fls)))))).
Definition exRQ : Combination := Z exR_body.

Lemma exRQ_ok : forall P env q, (forall X b h, P @ Fk env (Fk X (Fk b h)) ==> bt (q (X, b, h))) ->
  forall n e, exRQ @ Fk P (Fk env (Fk (ft n) e)) ==> bt (exR n q e).
Proof.
  intros P env q HP n. induction n as [|n IH]; intros e; apply Z_unfold; fold exRQ.
  - cbn [ft exR bt]. unfold exR_body, fls; run.
  - cbn [ft exR]. pose proof (viewQ_ok e) as V.
    destruct (viewOf e) as [f g|f g|X b h|c|]; cbn [encV] in V.
    + pose proof (IH f). pose proof (IH g).
      destruct (exR n q f), (exR n q g); cbn [bt orb] in *; unfold exR_body, orB; run.
    + pose proof (IH f). pose proof (IH g).
      destruct (exR n q f), (exR n q g); cbn [bt orb] in *; unfold exR_body, orB; run.
    + pose proof (HP X b h). pose proof (IH b). pose proof (IH h).
      destruct (q (X, b, h)), (exR n q b), (exR n q h); cbn [bt orb] in *; unfold exR_body, orB; run.
    + cbn [bt]. unfold exR_body, fls; run.
    + cbn [bt]. unfold exR_body, fls; run.
Qed.
Local Opaque exRQ.

(* the predicates: env = kt tf p f g, argument X b h *)
Definition predNQ : Combination := Eval cbv -[eqF indNQ RN] in to_tree
  (star "a" (un "a" "env" "r" (un "env" "kt" "e1" (un "e1" "tf" "e2" (un "e2" "p" "e3" (un "e3" "f" "g"
    (un "r" "X" "r2" (un "r2" "b" "h"
      (andB (eqT (Ref "X") (Val RN))
            (Val indNQ @@ fk (Ref "kt") (fk (Ref "tf") (fk (Ref "p") (fk (Ref "f") (fk (Ref "g") (Ref "h"))))))))))))))).
Lemma predNQ_ok : forall T K p f g X b h,
  predNQ @ Fk (Fk (ft K) (Fk (ft T) (Fk p (Fk f g)))) (Fk X (Fk b h)) ==>
    bt ((fun '(X, _, h) => ceq X RN && indN_ok T K p f g h) (X, b, h)).
Proof.
  intros. cbv beta iota. pose proof (eqF_ok X RN). pose proof (indNQ_ok T K p f g h).
  destruct (ceq X RN), (indN_ok T K p f g h); cbn [bt andb] in *; unfold predNQ, andB, eqT; run.
Qed.
Local Opaque predNQ.

(** ** attempt: input kt tf s0 p f g *)
Definition attemptQ : Combination := Eval cbv -[eqF nfQ exRQ predNQ bcaseQ] in to_tree
  (star "a" (un "a" "kt" "r1" (un "r1" "tf" "r2" (un "r2" "s0" "r3" (un "r3" "p" "r4" (un "r4" "f" "g"
    (orB (eqbT (fk (Ref "s0") (Ref "p")) (Ref "f") (Ref "g"))
      (case3 (Ref "s0")
         (orB (Val exRQ @@ fk (Val predNQ) (fk (fk (Ref "kt") (fk (Ref "tf") (Ref "r3"))) (fk (Val (ft 20)) (Ref "f"))))
              (Val exRQ @@ fk (Val predNQ) (fk (fk (Ref "kt") (fk (Ref "tf") (Ref "r3"))) (fk (Val (ft 20)) (Ref "g")))))
       "u" (case3 (Ref "u")
         (Val bcaseQ @@ fk (Ref "kt") (fk (Ref "tf") (fk (Ref "p") (fk (Ref "f") (Ref "g")))))
       "v" fls "v1" "v2" fls)
       "u1" "u2" fls)))))))).
Lemma attemptQ_ok : forall T K s0 p f g,
  attemptQ @ Fk (ft K) (Fk (ft T) (Fk s0 (Fk p (Fk f g)))) ==> bt (attempt T K s0 p f g).
Proof.
  intros. unfold attempt. rewrite ?existsb_app, ?existsb_recs.
  unfold r127.eqb, nfs. eqfacts T K (Fk s0 p) f g.
  destruct s0 as [|[|v|v1 v2]|u1 u2].
  - match goal with |- context [exR 20 ?q f] =>
      pose proof (exRQ_ok predNQ (Fk (ft K) (Fk (ft T) (Fk p (Fk f g)))) q (predNQ_ok T K p f g) 20 f);
      pose proof (exRQ_ok predNQ (Fk (ft K) (Fk (ft T) (Fk p (Fk f g)))) q (predNQ_ok T K p f g) 20 g);
      destruct (ceq (nf T K (Fk Lf p) f) (nf T K (Fk Lf p) g)), (exR 20 q f), (exR 20 q g) end;
    cbn [bt orb] in *; unfold attemptQ, orB; run.
  - pose proof (bcaseQ_ok T K p f g).
    destruct (ceq (nf T K (Fk (Sm Lf) p) f) (nf T K (Fk (Sm Lf) p) g)), (bcase_ok T K p f g);
    cbn [bt orb] in *; unfold attemptQ, orB; run.
  - destruct (ceq (nf T K _ f) (nf T K _ g)); cbn [bt orb] in *; unfold attemptQ, orB, fls; run.
  - destruct (ceq (nf T K _ f) (nf T K _ g)); cbn [bt orb] in *; unfold attemptQ, orB, fls; run.
  - destruct (ceq (nf T K _ f) (nf T K _ g)); cbn [bt orb] in *; unfold attemptQ, orB, fls; run.
Qed.
Local Opaque attemptQ.

(** ** via: input kt tf s f g *)
Definition viaQ : Combination := Eval cbv -[eqF nfQ tinfQ attemptQ] in to_tree
  (star "a" (un "a" "kt" "r1" (un "r1" "tf" "r2" (un "r2" "s" "r3" (un "r3" "f" "g"
    (case3 (tinfT (Ref "s") (Val unitJ)) fls
      "s1" (andB (andB (andB (eqT (Ref "s1") (fk (Ref "s") (Val sU)))
                             (eqbT (Ref "s") (Ref "f") (compT (compT (Ref "f") (Val 'fst)) (Val unitJ))))
                       (eqbT (Ref "s") (compT (compT (Ref "g") (Val 'fst)) (Val unitJ)) (Ref "g")))
                 (Val attemptQ @@ fk (Ref "kt") (fk (Ref "tf") (fk (Ref "s") (fk (Val sU)
                    (fk (compT (Ref "f") (Val 'fst)) (compT (Ref "g") (Val 'fst))))))))
      "p" "q" fls)))))).
Lemma viaQ_ok : forall T K s f g,
  viaQ @ Fk (ft K) (Fk (ft T) (Fk s (Fk f g))) ==> bt (via T K s f g).
Proof.
  intros. unfold via. pose proof (tinfQ_ok T s unitJ) as T1.
  destruct (tinfS T s unitJ) as [s'|]; cbn [optL] in T1; [|cbn [bt]; unfold viaQ, fls; run].
  unfold r127.eqb, nfs.
  pose proof (eqF_ok s' (Fk s sU)).
  eqfacts T K s f (comp (comp f 'fst) unitJ).
  eqfacts T K s (comp (comp g 'fst) unitJ) g.
  pose proof (attemptQ_ok T K s sU (comp f 'fst) (comp g 'fst)).
  destruct (ceq s' (Fk s sU)),
           (ceq (nf T K s f) (nf T K s (comp (comp f 'fst) unitJ))),
           (ceq (nf T K s (comp (comp g 'fst) unitJ)) (nf T K s g)),
           (attempt T K s sU (comp f 'fst) (comp g 'fst));
    cbn [bt andb] in *; unfold viaQ, andB, eqT; run.
Qed.
Local Opaque viaQ.

(** ** semantic equality *)
Definition seQ : Combination := Eval cbv -[eqF nfQ viaQ] in to_tree
  (star "a" (un "a" "kt" "r1" (un "r1" "tf" "r2" (un "r2" "s" "r3" (un "r3" "f" "g"
    (orB (eqbT (Ref "s") (Ref "f") (Ref "g")) (Val viaQ @@ Ref "a"))))))).
Lemma seQ_ok : forall T K s f g,
  seQ @ Fk (ft K) (Fk (ft T) (Fk s (Fk f g))) ==> bt (se_gen T K s f g).
Proof.
  intros. unfold se_gen, r127.eqb, nfs. eqfacts T K s f g. pose proof (viaQ_ok T K s f g).
  destruct (ceq (nf T K s f) (nf T K s g)), (via T K s f g); cbn [bt orb] in *; unfold seQ, orB; run.
Qed.
Local Opaque seQ.

(** The tree program, with the fuels of r127 *)
Definition semantic_equalQ : Combination := Eval cbv -[seQ] in to_tree
  (star "a" (Val seQ @@ fk (Val (ft 60)) (fk (Val (ft fuelT)) (Ref "a")))).

Theorem semantic_equalQ_ok : forall s f g,
  semantic_equalQ @ Fk s (Fk f g) ==> bt (semantic_equal s f g).
Proof. intros. pose proof (seQ_ok fuelT 60 s f g). unfold semantic_equalQ, semantic_equal; run. Qed.

Theorem semantic_equalQ_sound : forall s f g,
  semantic_equalQ @ Fk s (Fk f g) ==> 'K -> agreeS s f g.
Proof.
  intros s f g H. apply semantic_equal_sound.
  pose proof (eval_deterministic _ _ H _ (semantic_equalQ_ok s f g)) as E.
  destruct (semantic_equal s f g); [reflexivity|discriminate E].
Qed.

Local Opaque semantic_equalQ.

(** ** The answer as a companion boolean, of type Bool, curried like typed_equal *)
Definition bv (b : bool) : Combination := if b then booleans.tt else booleans.ff.
Definition semantic_equalB : Combination := Eval cbv -[semantic_equalQ] in to_tree
  (star "s" (star "f" (star "g"
    (Val semantic_equalQ @@ fk (Ref "s") (fk (Ref "f") (Ref "g")) @@ Val booleans.tt @@ Val booleans.ff)))).

Theorem semantic_equalB_ok : forall s f g,
  semantic_equalB @ s @r f @r g ==> bv (semantic_equal s f g).
Proof.
  intros. pose proof (semantic_equalQ_ok s f g).
  destruct (semantic_equal s f g); cbn [bt bv] in *; unfold semantic_equalB; run.
Qed.

Theorem semantic_equalB_sound : forall s f g,
  semantic_equalB @ s @r f @r g ==> booleans.tt -> agreeS s f g.
Proof.
  intros s f g H. apply semantic_equal_sound.
  pose proof (eval_deterministic _ _ H _ (semantic_equalB_ok s f g)) as E.
  destruct (semantic_equal s f g); [reflexivity|]. cbv in E. discriminate E.
Qed.

(** x = x + 0, by running the program *)
Theorem x_plus_0_by_program : semantic_equalB @ sN @r 'I @r plus0N ==> booleans.tt.
Proof. pose proof (semantic_equalB_ok sN 'I plus0N) as H. rewrite x_plus_0_check in H. exact H. Qed.

Print Assumptions semantic_equalQ_sound.
Print Assumptions semantic_equalB_sound.
Print Assumptions x_plus_0_by_program.
