(** * r110 (2026-12-04): proof_ontology4, stage B: the tree programs.
    - chkHF: r109's checker with holes, chkHt, as a tree program on
      Fk tb (Fk H c) (the table tb is an argument, as for r103's ruleQ0);
      chkSF4 c = chkHF (tableT4, (Lf, c)) computes chkS4 c.  chkSF4_iff
      against the relation chkR4.
    - extQ4: the extraction language of r104 (variable, constant, fork,
      left, right, stem_of) plus a stem constructor, so templates can build
      parameters such as pr p q from extracted parts.
    - subQF: fills the holes of a certificate with quoted certificates and
      quotes the rest (subQ). *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans department.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require Import r1 r92 r97 r98 r101 r103 r108 r109.
Open Scope string_scope.

Local Notation Lo := BigStep.functions.left_of.
Local Notation Ro := BigStep.functions.right_of.
Local Notation St := BigStep.updates.stem_of.
Local Notation get_s := BigStep.updates.get_s.

Local Ltac sp2 H := destruct (appl_inv _ _ _ _ H) as (? & ? & ?); clear H.
Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].
Local Opaque get_l get_r get_s equal nthQ instQ1 nthQ1 ruleQ0 premQ validJQ qP dqP.

(** ** The checker with holes *)
Definition chkH_body : Combination := Eval cbv -[ruleQ0 premQ nthQ1] in to_tree
  (star "self" (star "a"
    (case3 (Ref "a") none "u" none "tb" "b"
     (case3 (Ref "b") none "u" none "H" "c"
      (case3 (Ref "c") none "u" none "h" "d"
       (case3 (Ref "h") (Val nthQ1 @@ fk (Ref "d") (Ref "H")) "t"
         (case3 (Ref "d") none "u" none "P" "cs"
          (case3 (Ref "cs") none "u" none "c1" "c2"
           (case3 (Val ruleQ0 @@ fk (Ref "tb") (fk (Ref "t") (Ref "P"))) none "u" none "ps" "J"
            (case3 (Ref "ps") none "u" none "p1" "p2"
              (Val premQ @@ fk (Ref "p1") (Ref "self" @@ fk (Ref "tb") (fk (Ref "H") (Ref "c1")))
                 @@ (Val premQ @@ fk (Ref "p2") (Ref "self" @@ fk (Ref "tb") (fk (Ref "H") (Ref "c2"))))
                 @@ Val 'KI @@ Ref "J" @@ Val Lf)))))
        "p" "q" none)))))).
Definition chkHF : Combination := Z chkH_body.

Theorem chkHF_ok : forall tb H c, chkHF @ Fk tb (Fk H c) ==> chkHt tb H c.
Proof.
  intros tb H. fix IH 1. intros c. apply Z_unfold; fold chkHF.
  destruct c as [|u|h d]; [unfold chkH_body; run|unfold chkH_body; run|].
  destruct h as [|t|hx hy]; [|
  |unfold chkH_body; run].
  - pose proof (nthQ1_ok d H) as N. cbn [chkHt]. unfold chkH_body; run.
  - destruct d as [|u|P cs]; [unfold chkH_body; run|unfold chkH_body; run|].
    destruct cs as [|u|c1 c2]; [unfold chkH_body; run|unfold chkH_body; run|].
    cbn [chkHt]. pose proof (ruleQ0_ok tb t P) as R.
    destruct (ruleVt tb t P) as [|u|[|u|p1 p2] J]; try (unfold chkH_body; run; fail).
    pose proof (IH c1) as C1. pose proof (IH c2) as C2.
    pose proof (premQ_ok p1 (chkHt tb H c1)) as Q1. pose proof (premQ_ok p2 (chkHt tb H c2)) as Q2.
    destruct (premOK p1 (chkHt tb H c1)), (premOK p2 (chkHt tb H c2)); cbn [bt andb] in *; unfold chkH_body; run.
Qed.
Local Opaque chkHF.

Definition chkSF4 : Combination := Eval cbv -[chkHF tableT4] in to_tree
  (star "c" (Val chkHF @@ fk (Val tableT4) (fk (Val Lf) (Ref "c")))).
Theorem chkSF4_ok : forall c, chkSF4 @ c ==> chkS4 c.
Proof. intros c. pose proof (chkHF_ok tableT4 Lf c) as K. unfold chkSF4; run. Qed.

Lemma chkR4_fun : forall c J, chkR4 c J -> J = Lf \/ chkS4 c = J.
Proof.
  intros c J H. induction H as [c|t P c1 c2 p1 p2 J E H1 IH1 H2 IH2]; [left; reflexivity|right].
  unfold chkS4. rewrite chkH_rule. fold (chkS4 c1) (chkS4 c2). rewrite E. unfold RJ. cbn beta iota.
  assert (P1 : premOK p1 (chkS4 c1) = true)
    by (destruct IH1 as [->|<-]; [reflexivity|unfold premOK; destruct (chkS4 c1); try reflexivity; apply ceq_iff; reflexivity]).
  assert (P2 : premOK p2 (chkS4 c2) = true)
    by (destruct IH2 as [->|<-]; [reflexivity|unfold premOK; destruct (chkS4 c2); try reflexivity; apply ceq_iff; reflexivity]).
  rewrite P1, P2. reflexivity.
Qed.

Theorem chkSF4_iff : forall c J, J <> Lf -> (chkSF4 @ c ==> J <-> chkR4 c J).
Proof.
  intros c J HJ. split.
  - intros H. pose proof (eval_deterministic _ _ H _ (chkSF4_ok c)) as ->. apply chkS4_chkR4.
  - intros H. destruct (chkR4_fun _ _ H) as [->|<-]; [contradiction|apply chkSF4_ok].
Qed.

Corollary chkSF4_sound : forall c J, chkSF4 @ c ==> J -> J = Lf \/ (holdsJ J /\ validJ J = true).
Proof.
  intros c J H. pose proof (eval_deterministic _ _ H _ (chkSF4_ok c)) as ->.
  exact (chkR4_sound _ _ (chkS4_chkR4 c)).
Qed.

(** ** Extraction with a stem constructor *)
Fixpoint extT4 (tm L : Combination) : Combination :=
  match tm with
  | Fk Lf i => nthP i L
  | Fk (Sm Lf) c => c
  | Fk (Sm (Sm Lf)) (Fk a b) => Fk (extT4 a L) (extT4 b L)
  | Fk (Sm (Sm (Sm Lf))) a => Sm (extT4 a L)
  | Fk (Sm (Sm (Sm (Sm Lf)))) a => Lo (extT4 a L)
  | Fk (Sm (Sm (Sm (Sm (Sm Lf))))) a => Ro (extT4 a L)
  | Fk (Sm (Sm (Sm (Sm (Sm (Sm Lf)))))) a => St (extT4 a L)
  | _ => Lf
  end.
Definition ext4_body : Combination := Eval cbv -[get_l get_r get_s nthQ] in to_tree
  (star "self" (star "tm" (star "P"
    (case3 (Ref "tm") none "u" none "k" "a"
     (case3 (Ref "k") (Val nthQ @@ Ref "a" @@ Ref "P") "k1"
      (case3 (Ref "k1") (Ref "a") "k2"
       (case3 (Ref "k2")
          (case3 (Ref "a") none "u" none "x" "y" (fk (Ref "self" @@ Ref "x" @@ Ref "P") (Ref "self" @@ Ref "y" @@ Ref "P")))
        "k3" (case3 (Ref "k3") (sm (Ref "self" @@ Ref "a" @@ Ref "P"))
        "k4" (case3 (Ref "k4") (Val get_l @@ (Ref "self" @@ Ref "a" @@ Ref "P"))
        "k5" (case3 (Ref "k5") (Val get_r @@ (Ref "self" @@ Ref "a" @@ Ref "P"))
        "k6" (case3 (Ref "k6") (Val get_s @@ (Ref "self" @@ Ref "a" @@ Ref "P")) "u" none "p" "q" none)
        "p" "q" none) "p" "q" none) "p" "q" none) "p" "q" none) "p" "q" none) "p" "q" none))))).
Definition extQ4 : Combination := Z ext4_body.
Lemma extQ4_ok : forall tm P, extQ4 @ tm @r P ==> extT4 tm P.
Proof.
  fix IH 1. intros tm P. apply Z2_fold; fold extQ4.
  destruct tm as [|u|k a]; [unfold ext4_body; run|unfold ext4_body; run|].
  destruct k as [|k1|]; [pose proof (nthQ_ok a P) as N; sp2 N; unfold ext4_body; run| |unfold ext4_body; run].
  destruct k1 as [|k2|]; [unfold ext4_body; run| |unfold ext4_body; run].
  destruct k2 as [|k3|]; [|destruct k3 as [|k4|]; [|destruct k4 as [|k5|]; [|destruct k5 as [|k6|]; [|destruct k6|]|]|]|];
    cbn [extT4]; try (unfold ext4_body; run; fail).
  - destruct a as [|u|x y]; [unfold ext4_body; run|unfold ext4_body; run|].
    pose proof (IH x P) as A; pose proof (IH y P) as B; sp2 A; sp2 B. unfold ext4_body; run.
  - pose proof (IH a P) as A; sp2 A. unfold ext4_body; run.
  - pose proof (IH a P) as A; sp2 A. pose proof (get_l_spec (extT4 a P)). unfold ext4_body; run.
  - pose proof (IH a P) as A; sp2 A. pose proof (get_r_spec (extT4 a P)). unfold ext4_body; run.
  - pose proof (IH a P) as A; sp2 A. pose proof (get_s_spec (extT4 a P)). unfold ext4_body; run.
Qed.
Local Opaque extQ4.
Definition extQ4_1 : Combination := Eval cbv -[extQ4] in to_tree
  (star "a" (case3 (Ref "a") none "u" none "tm" "P" (Val extQ4 @@ Ref "tm" @@ Ref "P"))).
Lemma extQ4_1_ok : forall tm P, extQ4_1 @ Fk tm P ==> extT4 tm P.
Proof. intros tm P. pose proof (extQ4_ok tm P) as I1; sp2 I1. unfold extQ4_1; run. Qed.
Local Opaque extQ4_1.

(** ** Filling holes with quoted certificates *)
Fixpoint subQ (xs c : Combination) : Combination :=
  match c with
  | Fk Lf i => nthP i xs
  | Fk (Sm t) (Fk P (Fk c1 c2)) =>
      Fk (Fk (Sm (qT t)) (Fk (Fk (qT P) (Fk (Fk (subQ xs c1) (subQ xs c2)) Lf)) Lf)) Lf
  | _ => qT c
  end.
Definition subQ_body : Combination := Eval cbv -[qP nthQ1] in to_tree
  (star "self" (star "a" (case3 (Ref "a") none "u" none "xs" "c"
    (case3 (Ref "c") (Val Lf) "u" (Val qP @@ Ref "c") "h" "d"
     (case3 (Ref "h") (Val nthQ1 @@ fk (Ref "d") (Ref "xs")) "t"
       (case3 (Ref "d") (Val qP @@ Ref "c") "u" (Val qP @@ Ref "c") "P" "cs"
         (case3 (Ref "cs") (Val qP @@ Ref "c") "u" (Val qP @@ Ref "c") "c1" "c2"
           (fk (fk (sm (Val qP @@ Ref "t"))
                   (fk (fk (Val qP @@ Ref "P")
                           (fk (fk (Ref "self" @@ fk (Ref "xs") (Ref "c1")) (Ref "self" @@ fk (Ref "xs") (Ref "c2"))) (Val Lf)))
                       (Val Lf)))
               (Val Lf))))
       "p" "q" (Val qP @@ Ref "c")))))).
Definition subQF : Combination := Z subQ_body.
Theorem subQF_ok : forall xs c, subQF @ Fk xs c ==> subQ xs c.
Proof.
  intros xs. fix IH 1. intros c. apply Z_unfold; fold subQF.
  destruct c as [|u|h d]; [unfold subQ_body; run|pose proof (qP_ok (Sm u)); unfold subQ_body; run|].
  destruct h as [|t|hx hy].
  - pose proof (nthQ1_ok d xs) as N. cbn [subQ]. unfold subQ_body; run.
  - destruct d as [|u|P cs]; [pose proof (qP_ok (Fk (Sm t) Lf)); unfold subQ_body; run
                             |pose proof (qP_ok (Fk (Sm t) (Sm u))); unfold subQ_body; run|].
    destruct cs as [|u|c1 c2]; [pose proof (qP_ok (Fk (Sm t) (Fk P Lf))); unfold subQ_body; run
                               |pose proof (qP_ok (Fk (Sm t) (Fk P (Sm u)))); unfold subQ_body; run|].
    pose proof (IH c1) as C1. pose proof (IH c2) as C2. pose proof (qP_ok t). pose proof (qP_ok P).
    cbn [subQ]. unfold subQ_body; run.
  - pose proof (qP_ok (Fk (Fk hx hy) d)). unfold subQ_body; run.
Qed.

From Stdlib Require Import NArith.
From Reflect Require Import r99.
Eval vm_compute in [nsize chkHF; nsize chkSF4; nsize extQ4; nsize extQ4_1; nsize subQF].

Definition r110_results := (chkHF_ok, chkSF4_ok, chkR4_fun, chkSF4_iff, chkSF4_sound, extQ4_ok, extQ4_1_ok, subQF_ok).
Print Assumptions r110_results.
