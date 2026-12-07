(** * r103 (2026-12-04): stage 3, r101's checker chkS' as a tree program.
    chkSF = Z chk_body reads an (unquoted) certificate and returns the
    judgement chkS' proves, or Lf.  Its parts are tree programs, each proved
    to compute its Rocq function:
      nthQ (nthP), instQ (instT), validSQ (validS), validJQ (validJ),
      ruleQ0 tb (ruleV with the table tb as a parameter), premQ (premOK).
    chkSF_ok : chkSF @ c ==> chkS' c, and chkSF_iff against the relation chkR'. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions booleans department.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46.
From Reflect Require Import r1 r92 r97 r98 r101.
Open Scope string_scope.

Local Notation Lo := BigStep.functions.left_of.
Local Notation Ro := BigStep.functions.right_of.

Lemma Z2_fold : forall B a b w, B @ Z B @r a @r b ==> w -> Z B @ a @r b ==> w.
Proof.
  intros B a b w H. destruct (appl_inv _ _ _ _ H) as [p [Hp Hw]].
  assert (Hn : Z B @ a ==> p) by (apply Z_unfold; exact Hp).
  eapply eval_appl; [exact Hn|exact Hw].
Qed.

Local Ltac sp2 H := destruct (appl_inv _ _ _ _ H) as (? & ? & ?); clear H.
Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].
Local Opaque get_l get_r equal.

(** ** nthQ *)
Definition nth_body : Combination := Eval cbv -[get_l get_r] in to_tree
  (star "self" (star "i" (star "P"
    (case3 (Ref "i") (Val get_l @@ Ref "P") "j" (Ref "self" @@ Ref "j" @@ (Val get_r @@ Ref "P")) "a" "b" none)))).
Definition nthQ : Combination := Z nth_body.
Lemma nthQ_ok : forall i P, nthQ @ i @r P ==> nthP i P.
Proof.
  induction i as [|j IH|a _ b _]; intros P; apply Z2_fold; fold nthQ.
  - pose proof (get_l_spec P). unfold nth_body. run.
  - pose proof (get_r_spec P). specialize (IH (Ro P)). sp2 IH. unfold nth_body. run.
  - unfold nth_body. run.
Qed.
Local Opaque nthQ.

(** ** instQ *)
Definition inst_body : Combination := Eval cbv -[get_l get_r nthQ] in to_tree
  (star "self" (star "tm" (star "P"
    (case3 (Ref "tm") none "u" none "k" "a"
     (case3 (Ref "k") (Val nthQ @@ Ref "a" @@ Ref "P") "k1"
      (case3 (Ref "k1") (Ref "a") "k2"
       (case3 (Ref "k2")
          (case3 (Ref "a") none "u" none "x" "y" (fk (Ref "self" @@ Ref "x" @@ Ref "P") (Ref "self" @@ Ref "y" @@ Ref "P")))
        "k3" (case3 (Ref "k3") (sm (Ref "self" @@ Ref "a" @@ Ref "P"))
        "k4" (case3 (Ref "k4") (Val get_l @@ (Ref "self" @@ Ref "a" @@ Ref "P"))
        "k5" (case3 (Ref "k5") (Val get_r @@ (Ref "self" @@ Ref "a" @@ Ref "P")) "u" none "p" "q" none)
        "p" "q" none) "p" "q" none) "p" "q" none) "p" "q" none) "p" "q" none))))).
Definition instQ : Combination := Z inst_body.
Lemma instQ_ok : forall tm P, instQ @ tm @r P ==> instT tm P.
Proof.
  fix IH 1. intros tm P. apply Z2_fold; fold instQ.
  destruct tm as [|u|k a]; [unfold inst_body; run|unfold inst_body; run|].
  destruct k as [|k1|]; [pose proof (nthQ_ok a P) as N; sp2 N; unfold inst_body; run| |unfold inst_body; run].
  destruct k1 as [|k2|]; [unfold inst_body; run| |unfold inst_body; run].
  destruct k2 as [|k3|]; [|destruct k3 as [|k4|]; [|destruct k4 as [|k5|]; [|destruct k5|]|]|];
    cbn [instT]; try (unfold inst_body; run; fail).
  - destruct a as [|u|x y]; [unfold inst_body; run|unfold inst_body; run|].
    pose proof (IH x P) as A; pose proof (IH y P) as B; sp2 A; sp2 B. unfold inst_body; run.
  - pose proof (IH a P) as A; sp2 A. unfold inst_body; run.
  - pose proof (IH a P) as A; sp2 A. pose proof (get_l_spec (instT a P)). unfold inst_body; run.
  - pose proof (IH a P) as A; sp2 A. pose proof (get_r_spec (instT a P)). unfold inst_body; run.
Qed.
Local Opaque instQ.

(** ** validSQ, validJQ: booleans as bt (K / KI) *)
Definition vS_body : Combination := Eval cbv in to_tree
  (star "self" (star "s"
    (case3 (Ref "s") (Val 'K) "u"
      (case3 (Ref "u") (Val 'K) "u2" (case3 (Ref "u2") (Val 'KI) "u3"
         (case3 (Ref "u3") (Val 'K) "u4" (Val 'KI) "p" "q" (Val 'KI)) "p" "q" (Val 'KI)) "p" "q" (Val 'KI))
     "a" "b" (Ref "self" @@ Ref "a" @@ (Ref "self" @@ Ref "b") @@ Val 'KI)))).
Definition validSQ : Combination := Z vS_body.
Lemma validSQ_ok : forall s, validSQ @ s ==> bt (validS s).
Proof.
  fix IH 1. intros s. apply Z_unfold; fold validSQ.
  destruct s as [|[|[|[|u|]|]|]|a b]; cbn [validS]; try (unfold vS_body; run; fail).
  pose proof (IH a) as A; pose proof (IH b) as B.
  destruct (validS a), (validS b); cbn [bt andb] in *; unfold vS_body; run.
Qed.
Local Opaque validSQ.

Definition validJQ : Combination := Eval cbv -[validSQ] in to_tree
  (star "J" (case3 (Ref "J") (Val 'KI) "u" (Val 'KI) "h" "b"
    (case3 (Ref "b") (Val 'KI) "u" (Val 'KI) "s" "r"
      (case3 (Ref "r") (Val 'KI) "u" (Val 'KI) "x" "s2"
        (case3 (Ref "h") (Val validSQ @@ Ref "s") "h1"
           (case3 (Ref "h1") (Val validSQ @@ Ref "s" @@ (Val validSQ @@ Ref "s2") @@ Val 'KI) "u" (Val 'KI) "p" "q" (Val 'KI))
         "p" "q" (Val 'KI)))))).
Lemma validJQ_ok : forall J, validJQ @ J ==> bt (validJ J).
Proof.
  intros J. destruct J as [|u1|h b]; [unfold validJQ; run|unfold validJQ; run|].
  destruct h as [|[|h2|h3 h4]|h5 h6]; (destruct b as [|u0|s r0]; [|
    |destruct r0 as [|u2|x s2]]); cbn [validJ]; try (unfold validJQ; run; fail).
  - pose proof (validSQ_ok s) as A. unfold validJQ; run.
  - pose proof (validSQ_ok s) as A; pose proof (validSQ_ok s2) as B.
    destruct (validS s), (validS s2); cbn [bt andb] in *; unfold validJQ; run.
Qed.
Local Opaque validJQ.

(** Star abstraction inspects the head of an eta-reduced application, so an
    opaque program applied to two arguments in a head position blocks the
    construction.  The helpers below therefore take one argument, a fork. *)

(** ** ruleQ0: ruleV with the table as a parameter, on Fk tb (Fk t P) *)
Definition ruleVt (tb t P : Combination) : Combination :=
  let R := instT (nthP t tb) P in if validJ (Ro R) then R else Lf.
Lemma ruleVt_table : forall t P, ruleVt tableT t P = ruleV t P.
Proof. reflexivity. Qed.
Definition instQ1 : Combination := Eval cbv -[instQ] in to_tree
  (star "a" (case3 (Ref "a") none "u" none "tm" "P" (Val instQ @@ Ref "tm" @@ Ref "P"))).
Lemma instQ1_ok : forall tm P, instQ1 @ Fk tm P ==> instT tm P.
Proof. intros tm P. pose proof (instQ_ok tm P) as I1; sp2 I1. unfold instQ1; run. Qed.
Definition nthQ1 : Combination := Eval cbv -[nthQ] in to_tree
  (star "a" (case3 (Ref "a") none "u" none "i" "P" (Val nthQ @@ Ref "i" @@ Ref "P"))).
Lemma nthQ1_ok : forall i P, nthQ1 @ Fk i P ==> nthP i P.
Proof. intros i P. pose proof (nthQ_ok i P) as I1; sp2 I1. unfold nthQ1; run. Qed.
Local Opaque instQ1 nthQ1.
Definition ruleQ0 : Combination := Eval cbv -[instQ1 nthQ1 validJQ get_r] in to_tree
  (star "a" (case3 (Ref "a") none "u" none "tb" "b" (case3 (Ref "b") none "u" none "t" "P"
    (star "R" (Val validJQ @@ (Val get_r @@ Ref "R") @@ Ref "R" @@ Val Lf)
      @@ (Val instQ1 @@ fk (Val nthQ1 @@ fk (Ref "t") (Ref "tb")) (Ref "P")))))).
Lemma ruleQ0_ok : forall tb t P, ruleQ0 @ Fk tb (Fk t P) ==> ruleVt tb t P.
Proof.
  intros tb t P. unfold ruleVt.
  pose proof (nthQ1_ok t tb) as N.
  pose proof (instQ1_ok (nthP t tb) P) as I1.
  set (R := instT (nthP t tb) P) in *.
  pose proof (get_r_spec R). pose proof (validJQ_ok (Ro R)) as V.
  destruct (validJ (Ro R)); cbn [bt] in V; unfold ruleQ0; run.
Qed.
Local Opaque ruleQ0.

(** ** premQ, on Fk p r *)
Definition premB (p r : Combination) : bool :=
  match p with Lf => true | _ => if combination_eq_dec r p then true else false end.
Lemma premB_premOK : forall p r, premB p r = premOK p r.
Proof. intros p r; destruct p; cbn [premB premOK]; try rewrite ceq_dec_eq; reflexivity. Qed.
Definition premQ : Combination := Eval cbv -[equal] in to_tree
  (star "a" (case3 (Ref "a") none "u" none "p" "r"
    (case3 (Ref "p") (Val 'K) "u" (Val equal @@ Ref "r" @@ Ref "p") "x" "y" (Val equal @@ Ref "r" @@ Ref "p")))).
Lemma premQ_ok : forall p r, premQ @ Fk p r ==> bt (premOK p r).
Proof.
  intros p r. rewrite <- premB_premOK. pose proof (equal_bt r p) as E. sp2 E.
  destruct p as [|u|px py]; cbn [premB]; unfold premQ; run.
Qed.
Local Opaque premQ.

(** ** The checker program *)
Definition chk_body : Combination := Eval cbv -[ruleQ0 premQ tableT] in to_tree
  (star "self" (star "c"
    (case3 (Ref "c") none "u" none "h" "b"
     (case3 (Ref "h") none "t"
       (case3 (Ref "b") none "u" none "P" "cs"
        (case3 (Ref "cs") none "u" none "c1" "c2"
         (case3 (Val ruleQ0 @@ fk (Val tableT) (fk (Ref "t") (Ref "P"))) none "u" none "ps" "J"
          (case3 (Ref "ps") none "u" none "p1" "p2"
            (Val premQ @@ fk (Ref "p1") (Ref "self" @@ Ref "c1")
               @@ (Val premQ @@ fk (Ref "p2") (Ref "self" @@ Ref "c2"))
               @@ Val 'KI @@ Ref "J" @@ Val Lf)))))
      "p" "q" none)))).
Definition chkSF : Combination := Z chk_body.

Theorem chkSF_ok : forall c, chkSF @ c ==> chkS' c.
Proof.
  fix IH 1. intros c. apply Z_unfold; fold chkSF.
  destruct c as [|u|h b]; [unfold chk_body; run|unfold chk_body; run|].
  destruct h as [|t|hx hy]; [unfold chk_body; run| |unfold chk_body; run].
  destruct b as [|u|P cs]; [unfold chk_body; run|unfold chk_body; run|].
  destruct cs as [|u|c1 c2]; [unfold chk_body; run|unfold chk_body; run|].
  cbn [chkS']. pose proof (ruleQ0_ok tableT t P) as R. rewrite ruleVt_table in R.
  destruct (ruleV t P) as [|u|[|u|p1 p2] J]; try (unfold chk_body; run; fail).
  pose proof (IH c1) as C1. pose proof (IH c2) as C2.
  pose proof (premQ_ok p1 (chkS' c1)) as Q1. pose proof (premQ_ok p2 (chkS' c2)) as Q2.
  destruct (premOK p1 (chkS' c1)), (premOK p2 (chkS' c2)); cbn [bt andb] in *; unfold chk_body; run.
Qed.

(** ** Against the relation *)
Lemma chkR'_fun : forall c J, chkR' c J -> J = Lf \/ chkS' c = J.
Proof.
  intros c J H. induction H as [c|t P c1 c2 p1 p2 J E H1 IH1 H2 IH2]; [left; reflexivity|right].
  cbn [chkS']. rewrite E. unfold RJ. cbn beta iota.
  assert (P1 : premOK p1 (chkS' c1) = true)
    by (destruct IH1 as [->|<-]; [reflexivity|unfold premOK; destruct (chkS' c1); try reflexivity; apply ceq_iff; reflexivity]).
  assert (P2 : premOK p2 (chkS' c2) = true)
    by (destruct IH2 as [->|<-]; [reflexivity|unfold premOK; destruct (chkS' c2); try reflexivity; apply ceq_iff; reflexivity]).
  rewrite P1, P2. reflexivity.
Qed.

Theorem chkSF_iff : forall c J, J <> Lf -> (chkSF @ c ==> J <-> chkR' c J).
Proof.
  intros c J HJ. split.
  - intros H. pose proof (eval_deterministic _ _ H _ (chkSF_ok c)) as ->. apply chkS'_chkR'.
  - intros H. destruct (chkR'_fun _ _ H) as [->|<-]; [contradiction|apply chkSF_ok].
Qed.

Corollary chkSF_sound : forall c J, chkSF @ c ==> J -> J = Lf \/ (holdsJ J /\ validJ J = true).
Proof.
  intros c J H. pose proof (eval_deterministic _ _ H _ (chkSF_ok c)) as ->.
  exact (chkR'_sound _ _ (chkS'_chkR' c)).
Qed.

From Stdlib Require Import NArith.
From Reflect Require Import r99.
Eval vm_compute in [nsize chkSF; nsize instQ; nsize nthQ; nsize validSQ; nsize validJQ; nsize ruleQ0; nsize premQ; nsize tableT].

Definition r103_results := (nthQ_ok, instQ_ok, validSQ_ok, validJQ_ok, ruleQ0_ok, premQ_ok, chkSF_ok,
  chkR'_fun, chkSF_iff, chkSF_sound).
Print Assumptions r103_results.
