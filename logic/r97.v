(** * r97 (2026-12-04): stage 1 of porting ProofB's rules to programs.
    Sorts, values, agreement at a sort, the program formers the rules talk
    about (composition, pairing, constructors, two terminating recursors),
    their unfolding equations, uniqueness of recursion, and totality.
    - A sort is a tree: N = Lf, B = Sm Lf, U = Sm^3 Lf (unit, value Lf),
      and Fk s1 s2 (pairs  x '* y).  A signature [s1; ...; sk] is the
      right-nested product of its sorts; [N] is N.
    - Values: numerals for N; the companion's tt, ff for B.
    - agreeS s f g: at every value a of s, f @ a and g @ a return the same
      value or both diverge.  agreeS N is r92's agree.
    - totS s M s2: M maps every value of s to a value of s2. *)
From Stdlib Require Import String List Bool Arith Lia.
From Stdlib Require Import RelationClasses.
Import ListNotations.
From BigStep Require Import tree typing soundness booleans department.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r1 r92.
Open Scope string_scope.

Local Ltac fwd := split2; evaluate2; repeat first [eassumption | progress evaluate2].
Local Ltac detx := repeat match goal with
  H1 : ?e ==> ?x, H2 : ?e ==> ?y |- _ =>
    tryif constr_eq x y then fail else
    (pose proof (eval_deterministic _ _ H1 _ H2) as ?E; clear H2;
     first [discriminate E | injection E as ?E; subst | subst])
  end.

(** ** Sorts and values *)
Notation sN := Lf (only parsing).
Notation sB := (Sm Lf) (only parsing).
Notation sU := (Sm (Sm (Sm Lf))) (only parsing).

Fixpoint vals (s a : Combination) : Prop :=
  match s with
  | Lf => exists n, a = numeral n
  | Sm Lf => a = tt \/ a = ff
  | Sm (Sm (Sm Lf)) => a = Lf
  | Fk s1 s2 => exists x y, a = x '* y /\ vals s1 x /\ vals s2 y
  | _ => False
  end.

(** ** Agreement and totality *)
Definition agreeS (s f g : Combination) : Prop :=
  forall a, vals s a -> forall w, f @ a ==> w <-> g @ a ==> w.

Lemma agreeS_refl : forall s f, agreeS s f f. Proof. intros s f a _ w. tauto. Qed.
Lemma agreeS_sym : forall s f g, agreeS s f g -> agreeS s g f.
Proof. intros s f g H a Ha w. symmetry. apply H, Ha. Qed.
Lemma agreeS_trans : forall s f g h, agreeS s f g -> agreeS s g h -> agreeS s f h.
Proof. intros s f g h H1 H2 a Ha w. rewrite (H1 a Ha w). apply H2, Ha. Qed.
Instance agreeS_equiv : forall s, Equivalence (agreeS s).
Proof. intros s. split; [exact (agreeS_refl s)|exact (agreeS_sym s)|exact (agreeS_trans s)]. Qed.

(** r92's agree is agreement at the sort N (arguments are bare numerals). *)
Theorem agreeS_N_agree : forall f g, agreeS sN f g <-> agree f g.
Proof.
  intros f g. split.
  - intros H n w. apply H. exists n. reflexivity.
  - intros H a [n ->] w. apply H.
Qed.

Definition totS (s M s2 : Combination) : Prop :=
  forall a, vals s a -> exists v, M @ a ==> v /\ vals s2 v.

(** ** Program formers *)
Definition comp (f g : Combination) : Combination := 'S2['K1 f, g].
Definition pr (f g : Combination) : Combination := 'S2['S2['K1 'pair, f], g].

Lemma pair_ev : forall x y, 'pair @ x @r y ==> (x '* y).
Proof. intros. unfold pair_comb. evaluate2; repeat first [eassumption | progress evaluate2]. Qed.

Lemma K_iff : forall c a w, ('K1 c) @ a ==> w <-> w = c.
Proof. intros c a w. split; [intro H; det H (eval_k c a); reflexivity|intros ->; apply eval_k]. Qed.
Lemma I_iff : forall a w, 'I @ a ==> w <-> w = a.
Proof. intros a w. split; [intro H; det H (I_eval a); reflexivity|intros ->; apply I_eval]. Qed.
Lemma fst_iff : forall x y w, 'fst @ (x '* y) ==> w <-> w = x.
Proof. intros x y w. split; [intro H; det H (fst_pair x y); reflexivity|intros ->; apply fst_pair]. Qed.
Lemma snd_iff : forall x y w, 'snd @ (x '* y) ==> w <-> w = y.
Proof. intros x y w. split; [intro H; det H (snd_pair x y); reflexivity|intros ->; apply snd_pair]. Qed.
Lemma sucp_iff : forall x w, m19.sucp @ x ==> w <-> w = succ x.
Proof. intros x w. split; [intro H; det H (m19.sucp_eval x); reflexivity|intros ->; apply m19.sucp_eval]. Qed.

Lemma S2_iff : forall u v a w, 'S2[u, v] @ a ==> w <-> exists p q, u @ a ==> p /\ v @ a ==> q /\ p @ q ==> w.
Proof.
  intros u v a w. split; [apply S2_inv|]. intros [p [q [Hp [Hq Hw]]]]. eapply S2_fwd; eassumption.
Qed.
Lemma comp_iff : forall f g a w, comp f g @ a ==> w <-> exists v, g @ a ==> v /\ f @ v ==> w.
Proof.
  intros f g a w. unfold comp. rewrite S2_iff. split.
  - intros [p [q [Hp [Hq Hw]]]]. apply K_iff in Hp. subst. eauto.
  - intros [v [Hv Hw]]. exists f, v. split; [apply eval_k|auto].
Qed.
Lemma pr_iff : forall f g a w, pr f g @ a ==> w <-> exists x y, f @ a ==> x /\ g @ a ==> y /\ w = x '* y.
Proof.
  intros f g a w. unfold pr. rewrite S2_iff. split.
  - intros [p [q [Hp [Hq Hw]]]]. apply S2_iff in Hp as [p1 [p2 [Hp1 [Hp2 Hp12]]]]. apply K_iff in Hp1. subst.
    exists p2, q. split; [exact Hp2|]. split; [exact Hq|].
    pose proof (app2 _ _ _ _ _ Hp12 Hw) as E. det E (pair_ev p2 q). reflexivity.
  - intros [x [y [Hx [Hy ->]]]]. destruct (app2_inv _ _ _ _ (pair_ev x y)) as [p [Hp Hpw]].
    exists p, y. split; [|split; [exact Hy|exact Hpw]].
    apply S2_iff. exists 'pair, x. split; [apply eval_k|split; [exact Hx|exact Hp]].
Qed.

(** Three-argument forms: form3 X b h behaves as  a |-> X a b h,  with b and h
    visible.  The argument comes first so that a recursive call  self a' b h
    waits for its argument (r92's lesson: self b h alone would be computed
    eagerly, and diverge). *)
Definition form3 (X b h : Combination) : Combination := 'S2['S2['S2['K1 X, 'I], 'K1 b], 'K1 h].
Lemma form3_iff : forall X b h a w, form3 X b h @ a ==> w <-> X @ a @r b @r h ==> w.
Proof.
  intros X b h a w. unfold form3. rewrite S2_iff. split.
  - intros [p [q [Hp [Hq Hw]]]]. apply K_iff in Hq. subst q.
    apply S2_iff in Hp as [p1 [p2 [Hp1 [Hp2 Hp12]]]]. apply K_iff in Hp2. subst p2.
    apply S2_iff in Hp1 as [n1 [n2 [Hn1 [Hn2 Hn12]]]]. apply K_iff in Hn1. apply I_iff in Hn2. subst.
    eapply eval_appl; [eapply eval_appl; [exact Hn12|exact Hp12]|exact Hw].
  - intros H. destruct (appl_inv _ _ _ _ H) as [p [Hp Hw]]. destruct (app2_inv _ _ _ _ Hp) as [q [Hq Hp']].
    exists p, h. split; [|split; [apply eval_k|exact Hw]].
    apply S2_iff. exists q, b. split; [|split; [apply eval_k|exact Hp']].
    apply S2_iff. exists X, a. split; [apply eval_k|split; [apply I_eval|exact Hq]].
Qed.

(** ** Terminating recursors with parameters, and the boolean case.
    The argument is a pair  x '* q:  x is the recursion argument, q the
    parameters.  Numerals and booleans select a branch when applied to a
    pair (zero, tt pick the first; succ m, ff pass m, - to the second); the
    branch is then applied to q.
      recN b h (zero '* q)      = b q
      recN b h (succ m '* q)    = h ((m '* q) '* recN b h (m '* q))
      bcase G H (tt '* q) = G q,   bcase G H (ff '* q) = H q *)
Definition RN_body : Combination := Eval cbv in to_tree
  (star "self" (star "a" (star "b" (star "h"
    (Val 'fst @@ Ref "a"
       @@ (Ref "b" ''* star "m" (star "q" (Ref "h" @@ ((Ref "m" ''* Ref "q") ''*
              (Ref "self" @@ (Ref "m" ''* Ref "q") @@ Ref "b" @@ Ref "h")))))
       @@ (Val 'snd @@ Ref "a")))))).
Definition BC : Combination := Eval cbv in to_tree
  (star "a" (star "G" (star "H" (Val 'fst @@ Ref "a" @@ (Ref "G" ''* Ref "H") @@ (Val 'snd @@ Ref "a"))))).
Definition RN : Combination := Z RN_body.
Definition recN (b h : Combination) : Combination := form3 RN b h.
Definition bcase (G H : Combination) : Combination := form3 BC G H.

Lemma Z3_fold : forall B a b h w, B @ Z B @r a @r b @r h ==> w -> Z B @ a @r b @r h ==> w.
Proof.
  intros B a b h w H.
  destruct (appl_inv _ _ _ _ H) as [p [Hp Hw]]. destruct (appl_inv _ _ _ _ Hp) as [q [Hq Hp']].
  assert (Hn : Z B @ a ==> q) by (apply Z_unfold; exact Hq).
  eapply eval_appl; [eapply eval_appl; [exact Hn|exact Hp']|exact Hw].
Qed.
Lemma Z3_unfold : forall B a b h w, Z B @ a @r b @r h ==> w -> B @ Z B @r a @r b @r h ==> w.
Proof.
  intros B a b h w H.
  destruct (appl_inv _ _ _ _ H) as [p [Hp Hw]]. destruct (app2_inv _ _ _ _ Hp) as [q [Hq Hp']].
  apply Z_unfold_inv in Hq.
  eapply eval_appl; [eapply eval_appl; [exact Hq|exact Hp']|exact Hw].
Qed.
Lemma split3 : forall X a b h w, X @ a @r b @r h ==> w ->
  exists p q, X @ a ==> p /\ p @ b ==> q /\ q @ h ==> w.
Proof.
  intros X a b h w H. destruct (appl_inv _ _ _ _ H) as [p [Hp Hw]]. destruct (app2_inv _ _ _ _ Hp) as [q [Hq Hp']].
  eauto.
Qed.
Lemma join3 : forall X a b h w p q, X @ a ==> p -> p @ b ==> q -> q @ h ==> w -> X @ a @r b @r h ==> w.
Proof. intros. eapply eval_appl; [eapply eval_appl; eassumption|eassumption]. Qed.
Lemma RN_fold : forall a b h w, RN_body @ RN @r a @r b @r h ==> w -> RN @ a @r b @r h ==> w.
Proof. exact (Z3_fold RN_body). Qed.
Lemma RN_unfold : forall a b h w, RN @ a @r b @r h ==> w -> RN_body @ RN @r a @r b @r h ==> w.
Proof. exact (Z3_unfold RN_body). Qed.
Local Opaque RN.

Lemma RN_zero : forall q b h w, RN @ (zero '* q) @r b @r h ==> w <-> b @ q ==> w.
Proof.
  intros q b h w. split; intro H.
  - apply RN_unfold in H. unfold RN_body, zero in H. crunch; crunch; detx; assumption.
  - apply RN_fold. unfold RN_body, zero. fwd.
Qed.
Lemma RN_succ : forall m q b h w, RN @ (succ m '* q) @r b @r h ==> w <->
  exists r, RN @ (m '* q) @r b @r h ==> r /\ h @ ((m '* q) '* r) ==> w.
Proof.
  intros m q b h w. split; intro H.
  - apply RN_unfold in H. unfold RN_body, succ in H. crunch; crunch; crunch; detx.
    eexists; split; [eapply join3; eassumption|eassumption].
  - destruct H as [r [Hr Hw]]. destruct (split3 _ _ _ _ _ Hr) as [p1 [p2 [H1 [H2 H3]]]].
    apply RN_fold. unfold RN_body, succ. fwd.
Qed.
Lemma BC_tt : forall q G H w, BC @ (tt '* q) @r G @r H ==> w <-> G @ q ==> w.
Proof.
  intros q G H w. split; intro K.
  - unfold BC, tt in K. crunch; crunch; detx; assumption.
  - unfold BC, tt. fwd.
Qed.
Lemma BC_ff : forall q G H w, BC @ (ff '* q) @r G @r H ==> w <-> H @ q ==> w.
Proof.
  intros q G H w. split; intro K.
  - unfold BC, ff in K. crunch; crunch; detx; assumption.
  - unfold BC, ff. fwd.
Qed.

(** ** The maps the rules use *)
Definition at0 (c : Combination) : Combination := pr ('K1 c) 'I.          (* q |-> c '* q *)
Definition stepNm : Combination := pr (comp m19.sucp 'fst) 'snd.          (* m '* q |-> succ m '* q *)
Definition withI (f : Combination) : Combination := pr 'I f.             (* a |-> a '* f a *)

Ltac inv1 := match goal with
  | H : comp _ _ @ _ ==> _ |- _ => apply comp_iff in H as (? & ? & ?)
  | H : pr _ _ @ _ ==> _ |- _ => apply pr_iff in H as (? & ? & ? & ? & ?); subst
  | H : ('K1 _) @ _ ==> _ |- _ => apply K_iff in H; subst
  | H : 'I @ _ ==> _ |- _ => apply I_iff in H; subst
  | H : 'fst @ (_ '* _) ==> _ |- _ => apply fst_iff in H; subst
  | H : 'snd @ (_ '* _) ==> _ |- _ => apply snd_iff in H; subst
  | H : m19.sucp @ _ ==> _ |- _ => apply sucp_iff in H; subst
  | H : _ '* _ = _ '* _ |- _ => injection H as ? ?; subst
  end.
Ltac invs := repeat inv1.
Ltac mk1 := first
  [ apply comp_iff; eexists; split
  | apply pr_iff; do 2 eexists; split; [|split]
  | apply eval_k | apply I_eval | apply fst_pair | apply snd_pair | apply m19.sucp_eval
  | eassumption | reflexivity ].
Ltac mk := repeat mk1.

Lemma at0_iff : forall f c q w, comp f (at0 c) @ q ==> w <-> f @ (c '* q) ==> w.
Proof. intros. unfold at0. split; intro H; [invs; assumption|mk]. Qed.
Lemma stepN_iff : forall f x q w, comp f stepNm @ (x '* q) ==> w <-> f @ (succ x '* q) ==> w.
Proof. intros. unfold stepNm. split; intro H; [invs; assumption|mk]. Qed.
Lemma withI_iff : forall h f a w, comp h (withI f) @ a ==> w <-> exists r, f @ a ==> r /\ h @ (a '* r) ==> w.
Proof. intros. unfold withI. split; intro H; [invs; eauto|destruct H as [r [Hr Hw]]; mk]. Qed.

(** ** Uniqueness of recursion: the induction principles, for two-way agreement *)
Theorem indN_unique : forall p f b h,
  agreeS p (comp f (at0 zero)) b ->
  agreeS (Fk sN p) (comp f stepNm) (comp h (withI f)) ->
  agreeS (Fk sN p) f (recN b h).
Proof.
  intros p f b h Hb Hs a (x & q & -> & [n ->] & Hq).
  induction n as [|n IH]; intros w; unfold recN; rewrite form3_iff; cbn [numeral].
  - rewrite RN_zero, <- (Hb q Hq w), at0_iff. reflexivity.
  - rewrite RN_succ, <- stepN_iff, (Hs (numeral n '* q)), withI_iff.
    + split; intros [r [Hr Hw]]; exists r; (split; [|exact Hw]).
      * apply form3_iff, IH, Hr.
      * apply IH, form3_iff, Hr.
    + exists (numeral n), q. split; [reflexivity|split; [exists n; reflexivity|exact Hq]].
Qed.

Theorem bcase_unique : forall p f G H,
  agreeS p (comp f (at0 tt)) G -> agreeS p (comp f (at0 ff)) H ->
  agreeS (Fk sB p) f (bcase G H).
Proof.
  intros p f G H HG HH a (x & q & -> & [-> | ->] & Hq) w; unfold bcase; rewrite form3_iff.
  - rewrite BC_tt, <- (HG q Hq w), at0_iff. reflexivity.
  - rewrite BC_ff, <- (HH q Hq w), at0_iff. reflexivity.
Qed.

(** The recursors at their constructors, as agreements (any parameters). *)
Lemma recN_zero_eq : forall p b h, agreeS p (comp (recN b h) (at0 zero)) b.
Proof. intros p b h q _ w. rewrite at0_iff. unfold recN. rewrite form3_iff, RN_zero. reflexivity. Qed.
Lemma recN_succ_eq : forall p b h, agreeS (Fk sN p) (comp (recN b h) stepNm) (comp h (withI (recN b h))).
Proof.
  intros p b h a (x & q & -> & _ & _) w. rewrite stepN_iff, withI_iff. unfold recN. rewrite form3_iff, RN_succ.
  setoid_rewrite form3_iff. reflexivity.
Qed.
Lemma bcase_tt_eq : forall p G H, agreeS p (comp (bcase G H) (at0 tt)) G.
Proof. intros p G H q _ w. rewrite at0_iff. unfold bcase. rewrite form3_iff, BC_tt. reflexivity. Qed.
Lemma bcase_ff_eq : forall p G H, agreeS p (comp (bcase G H) (at0 ff)) H.
Proof. intros p G H q _ w. rewrite at0_iff. unfold bcase. rewrite form3_iff, BC_ff. reflexivity. Qed.

(** ** Totality *)
Lemma tot_I : forall s, totS s 'I s.
Proof. intros s a Ha. exists a. split; [apply I_eval|exact Ha]. Qed.
Lemma tot_fst : forall s1 s2, totS (Fk s1 s2) 'fst s1.
Proof. intros s1 s2 a (x & y & -> & Hx & _). exists x. split; [apply fst_pair|exact Hx]. Qed.
Lemma tot_snd : forall s1 s2, totS (Fk s1 s2) 'snd s2.
Proof. intros s1 s2 a (x & y & -> & _ & Hy). exists y. split; [apply snd_pair|exact Hy]. Qed.
Lemma tot_comp : forall s0 s1 s2 f g, totS s1 f s2 -> totS s0 g s1 -> totS s0 (comp f g) s2.
Proof.
  intros s0 s1 s2 f g Hf Hg a Ha. destruct (Hg a Ha) as [v [Hv Hv']]. destruct (Hf v Hv') as [u [Hu Hu']].
  exists u. split; [apply comp_iff; eauto|exact Hu'].
Qed.
Lemma tot_pr : forall s0 s1 s2 f g, totS s0 f s1 -> totS s0 g s2 -> totS s0 (pr f g) (Fk s1 s2).
Proof.
  intros s0 s1 s2 f g Hf Hg a Ha. destruct (Hf a Ha) as [x [Hx Hx']]. destruct (Hg a Ha) as [y [Hy Hy']].
  exists (x '* y). split; [apply pr_iff; eauto|exists x, y; auto].
Qed.
Lemma tot_K : forall s0 s c, vals s c -> totS s0 ('K1 c) s.
Proof. intros s0 s c Hc a _. exists c. split; [apply eval_k|exact Hc]. Qed.
Lemma vals_zero : vals sN zero. Proof. exists 0. reflexivity. Qed.
Lemma vals_tt : vals sB tt. Proof. left. reflexivity. Qed.
Lemma vals_ff : vals sB ff. Proof. right. reflexivity. Qed.
Lemma vals_unit : vals sU Lf. Proof. reflexivity. Qed.
Lemma tot_sucp : totS sN m19.sucp sN.
Proof. intros a [n ->]. exists (numeral (S n)). split; [apply m19.sucp_eval|exists (S n); reflexivity]. Qed.
Theorem tot_recN : forall p s b h, totS p b s -> totS (Fk (Fk sN p) s) h s -> totS (Fk sN p) (recN b h) s.
Proof.
  intros p s b h Hb Hh a (x & q & -> & [n ->] & Hq). unfold recN. setoid_rewrite form3_iff.
  induction n as [|n IH]; cbn [numeral].
  - destruct (Hb q Hq) as [v [Hv Hv']]. exists v. split; [apply RN_zero, Hv|exact Hv'].
  - destruct IH as [r [Hr Hr']].
    destruct (Hh ((numeral n '* q) '* r)) as [v [Hv Hv']].
    + exists (numeral n '* q), r. split; [reflexivity|split; [|exact Hr']]. exists (numeral n), q. split; [reflexivity|split; [exists n; reflexivity|exact Hq]].
    + exists v. split; [apply RN_succ; eauto|exact Hv'].
Qed.
Theorem tot_bcase : forall p s G H, totS p G s -> totS p H s -> totS (Fk sB p) (bcase G H) s.
Proof.
  intros p s G H HG HH a (x & q & -> & [-> | ->] & Hq); unfold bcase; setoid_rewrite form3_iff.
  - destruct (HG q Hq) as [v [Hv Hv']]. exists v. split; [apply BC_tt, Hv|exact Hv'].
  - destruct (HH q Hq) as [v [Hv Hv']]. exists v. split; [apply BC_ff, Hv|exact Hv'].
Qed.

Definition r97_results := (agreeS_equiv, agreeS_N_agree, comp_iff, pr_iff, form3_iff, RN_zero, RN_succ,
  BC_tt, BC_ff, indN_unique, bcase_unique, recN_zero_eq, recN_succ_eq,
  bcase_tt_eq, bcase_ff_eq, tot_comp, tot_pr, tot_recN, tot_bcase).
Print Assumptions r97_results.
