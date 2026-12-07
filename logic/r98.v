(** * r98 (2026-12-04): stage 2 -- a checker for judgements about programs.
    Three judgements, encoded as trees:
      EqJ s f g     agreeS s f g     (f and g agree at sort s)
      TotJ s M s2   totS s M s2      (M maps values of s to values of s2)
      EvJ f a v     f @ a ==> v      (a run)
    A certificate is
      Fk Lf (Fk P _)                 run: f = first of P, a = second; v by evaluation
      Fk (Sm t) (Fk P (Fk c1 c2))    rule t with parameters P (a tuple of up to five
                                     trees) and sub-certificates c1, c2.
    Every rule is parametric: from its parameters it builds its (at most two)
    premises and its conclusion; the checker compares the premises with what
    c1 and c2 prove.  Side conditions on maps are TotJ premises, so they are
    decided by the same checker.  chkS d c computes the judgement proved by
    c (Lf for refusal), running with fuel d; chkR is the relation (no fuel). *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness booleans department.
From BigStep Require lists identifiers functions.
From Meta Require m19.
From Reflect Require Import r1 r92 r97.
Open Scope string_scope.

Local Notation Lo := BigStep.functions.left_of.
Local Notation Ro := BigStep.functions.right_of.
Local Ltac detx := repeat match goal with
  H1 : ?e ==> ?x, H2 : ?e ==> ?y |- _ =>
    tryif constr_eq x y then fail else
    (pose proof (eval_deterministic _ _ H1 _ H2) as ?E; clear H2;
     first [discriminate E | injection E as ?E; subst | subst])
  end.

(** ** Judgements *)
Definition EqJ (s f g : Combination) : Combination := Fk Lf (Fk s (Fk f g)).
Definition TotJ (s M s2 : Combination) : Combination := Fk (Sm Lf) (Fk s (Fk M s2)).
Definition EvJ (f a v : Combination) : Combination := Fk (Sm (Sm Lf)) (Fk f (Fk a v)).

Definition holdsJ (J : Combination) : Prop :=
  match J with
  | Fk Lf (Fk s (Fk f g)) => agreeS s f g
  | Fk (Sm Lf) (Fk s (Fk M s2)) => totS s M s2
  | Fk (Sm (Sm Lf)) (Fk f (Fk a v)) => f @ a ==> v
  | _ => True
  end.

(** ** The semantic content of each rule *)
Lemma congSL_s : forall s f g u, agreeS s f g -> agreeS s ('S2[f, u]) ('S2[g, u]).
Proof.
  intros s f g u H a Ha w. rewrite !S2_iff.
  split; intros (p & q & Hp & Hq & Hw); exists p, q; (split; [apply (H a Ha)|]); auto.
Qed.
Lemma congSR_s : forall s u f g, agreeS s f g -> agreeS s ('S2[u, f]) ('S2[u, g]).
Proof.
  intros s u f g H a Ha w. rewrite !S2_iff.
  split; intros (p & q & Hp & Hq & Hw); exists p, q; (split; [exact Hp|split; [apply (H a Ha)|]]); auto.
Qed.
Lemma pre_s : forall s' M s f g, agreeS s f g -> totS s' M s -> agreeS s' (comp f M) (comp g M).
Proof.
  intros s' M s f g H HM a Ha w. destruct (HM a Ha) as [v [Hv Hv']]. rewrite !comp_iff.
  split; intros (v' & Hv1 & Hw); det Hv1 Hv; exists v; split; auto; apply (H v Hv'); exact Hw.
Qed.
Lemma law0_s : forall s a, agreeS s (comp a 'I) a.
Proof. intros s f a _ w. split; intro H; invs; mk. Qed.
Lemma law1_s : forall s a, agreeS s (comp 'I a) a.
Proof. intros s f a _ w. split; intro H; invs; mk. Qed.
Lemma assoc_s : forall s f g h, agreeS s (comp (comp f g) h) (comp f (comp g h)).
Proof. intros s f g h a _ w. split; intro H; invs; mk. Qed.
Lemma sdist_s : forall s u v M, agreeS s (comp ('S2[u, v]) M) ('S2[comp u M, comp v M]).
Proof.
  intros s u v M a _ w. rewrite comp_iff, !S2_iff. split.
  - intros (m & Hm & H). apply S2_iff in H as (p & q & Hp & Hq & Hw). exists p, q.
    split; [apply comp_iff; eauto|split; [apply comp_iff; eauto|exact Hw]].
  - intros (p & q & Hp & Hq & Hw). apply comp_iff in Hp as (m & Hm & Hp). apply comp_iff in Hq as (m' & Hm' & Hq).
    det Hm' Hm. exists m. split; [exact Hm|apply S2_iff; eauto].
Qed.
Lemma kabs_s : forall s s2 c M, totS s M s2 -> agreeS s (comp ('K1 c) M) ('K1 c).
Proof.
  intros s s2 c M HM a Ha w. destruct (HM a Ha) as [v [Hv _]]. rewrite comp_iff, K_iff.
  split; [intros (v' & _ & Hw); apply K_iff in Hw; exact Hw|intros ->; exists v; split; [exact Hv|apply eval_k]].
Qed.
Lemma fstpr_s : forall s s2 f g, totS s g s2 -> agreeS s (comp 'fst (pr f g)) f.
Proof.
  intros s s2 f g Hg a Ha w. destruct (Hg a Ha) as [y [Hy _]].
  split; intro H; [invs; assumption|mk].
Qed.
Lemma sndpr_s : forall s s2 f g, totS s f s2 -> agreeS s (comp 'snd (pr f g)) g.
Proof.
  intros s s2 f g Hf a Ha w. destruct (Hf a Ha) as [x [Hx _]].
  split; intro H; [invs; assumption|mk].
Qed.
Lemma etapr_s : forall s s1 s2 M, totS s M (Fk s1 s2) -> agreeS s (pr (comp 'fst M) (comp 'snd M)) M.
Proof.
  intros s s1 s2 M HM a Ha w. destruct (HM a Ha) as (v & Hv & (x & y & -> & _ & _)).
  split; intro H; [invs; detx; invs; assumption|det H Hv; mk].
Qed.
Lemma unitK_s : forall s M, totS s M sU -> agreeS s M ('K1 Lf).
Proof.
  intros s M HM a Ha w. destruct (HM a Ha) as (v & Hv & Hv'). cbn [vals] in Hv'. subst v.
  rewrite K_iff. split; [intro H; det H Hv; reflexivity|intros ->; exact Hv].
Qed.
Lemma recTS_s : forall u s, agreeS sN (comp (recT u s) m19.sucp) ('S2[s, recT u s]).
Proof. intros u s. apply agreeS_N_agree, law2_agree. Qed.
Lemma indT_s : forall f s u, agreeS sN (comp f m19.sucp) ('S2[s, f]) -> f @ zero ==> u -> agreeS sN f (recT u s).
Proof. intros f s u H Hu. apply agreeS_N_agree, ind_agree; [exact Hu|apply agreeS_N_agree, H]. Qed.

(** ** The rule table.  rule n x1 .. x5 = Fk (Fk p1 p2) J: premises p1, p2
    (Lf = no premise) and conclusion J; Lf for an unused number. *)
Definition RJ (p1 p2 J : Combination) : Combination := Fk (Fk p1 p2) J.
Notation NP := Lf (only parsing).

Definition ruleN (n : nat) (x1 x2 x3 x4 x5 : Combination) : Combination :=
  match n with
  (* equivalence and congruence *)
  | 0 => RJ NP NP (EqJ x1 x2 x2)                                              (* refl s f *)
  | 1 => RJ (EqJ x1 x2 x3) NP (EqJ x1 x3 x2)                                  (* sym s f g *)
  | 2 => RJ (EqJ x1 x2 x3) (EqJ x1 x3 x4) (EqJ x1 x2 x4)                      (* trans s f g h *)
  | 3 => RJ (EqJ x1 x2 x3) NP (EqJ x1 ('S2[x2, x4]) ('S2[x3, x4]))            (* congSL s f g u *)
  | 4 => RJ (EqJ x1 x3 x4) NP (EqJ x1 ('S2[x2, x3]) ('S2[x2, x4]))            (* congSR s u f g *)
  | 5 => RJ (EqJ x3 x4 x5) (TotJ x1 x2 x3) (EqJ x1 (comp x4 x2) (comp x5 x2))  (* pre s' M s f g *)
  (* laws *)
  | 6 => RJ NP NP (EqJ x1 (comp x2 'I) x2)                                    (* law0 s a *)
  | 7 => RJ NP NP (EqJ x1 (comp 'I x2) x2)                                    (* law1 s a *)
  | 8 => RJ NP NP (EqJ x1 (comp (comp x2 x3) x4) (comp x2 (comp x3 x4)))      (* assoc s f g h *)
  | 9 => RJ NP NP (EqJ x1 (comp ('S2[x2, x3]) x4) ('S2[comp x2 x4, comp x3 x4])) (* sdist s u v M *)
  | 10 => RJ (TotJ x1 x4 x2) NP (EqJ x1 (comp ('K1 x3) x4) ('K1 x3))          (* kabs s s2 c M *)
  | 11 => RJ (TotJ x1 x4 x2) NP (EqJ x1 (comp 'fst (pr x3 x4)) x3)            (* fstpr s s2 f g *)
  | 12 => RJ (TotJ x1 x3 x2) NP (EqJ x1 (comp 'snd (pr x3 x4)) x4)            (* sndpr s s2 f g *)
  | 13 => RJ (TotJ x1 x4 (Fk x2 x3)) NP (EqJ x1 (pr (comp 'fst x4) (comp 'snd x4)) x4) (* etapr s s1 s2 M *)
  | 14 => RJ (TotJ x1 x2 sU) NP (EqJ x1 x2 ('K1 Lf))                          (* unitK s M *)
  | 15 => RJ NP NP (EqJ x1 (comp (recN x2 x3) (at0 zero)) x2)                 (* recN0 p b h *)
  | 16 => RJ NP NP (EqJ (Fk sN x1) (comp (recN x2 x3) stepNm) (comp x3 (withI (recN x2 x3)))) (* recNS *)
  | 17 => RJ NP NP (EqJ x1 (comp (bcase x2 x3) (at0 tt)) x2)                  (* bcT p G H *)
  | 18 => RJ NP NP (EqJ x1 (comp (bcase x2 x3) (at0 ff)) x3)                  (* bcF p G H *)
  | 19 => RJ NP NP (EqJ sN (comp (recT x1 x2) m19.sucp) ('S2[x2, recT x1 x2])) (* recTS u s *)
  (* induction and case *)
  | 20 => RJ (EqJ x1 (comp x2 (at0 zero)) x3) (EqJ (Fk sN x1) (comp x2 stepNm) (comp x4 (withI x2)))
             (EqJ (Fk sN x1) x2 (recN x3 x4))                                (* indN p f b h *)
  | 21 => RJ (EqJ x1 (comp x2 (at0 tt)) x3) (EqJ x1 (comp x2 (at0 ff)) x4)
             (EqJ (Fk sB x1) x2 (bcase x3 x4))                               (* bcase p f G H *)
  (* totality *)
  | 22 => RJ NP NP (TotJ x1 'I x1)                                            (* tI s *)
  | 23 => RJ NP NP (TotJ (Fk x1 x2) 'fst x1)                                  (* tfst s1 s2 *)
  | 24 => RJ NP NP (TotJ (Fk x1 x2) 'snd x2)                                  (* tsnd s1 s2 *)
  | 25 => RJ (TotJ x2 x4 x3) (TotJ x1 x5 x2) (TotJ x1 (comp x4 x5) x3)        (* tcomp s0 s1 s2 f g *)
  | 26 => RJ (TotJ x1 x4 x2) (TotJ x1 x5 x3) (TotJ x1 (pr x4 x5) (Fk x2 x3))  (* tpr s0 s1 s2 f g *)
  | 27 => RJ NP NP (TotJ x1 ('K1 zero) sN)                                    (* tzero s0 *)
  | 28 => RJ NP NP (TotJ x1 ('K1 tt) sB)                                      (* ttt s0 *)
  | 29 => RJ NP NP (TotJ x1 ('K1 ff) sB)                                      (* tff s0 *)
  | 30 => RJ NP NP (TotJ x1 ('K1 Lf) sU)                                      (* tunit s0 *)
  | 31 => RJ NP NP (TotJ sN m19.sucp sN)                                      (* tsucp *)
  | 32 => RJ (TotJ x1 x3 x2) (TotJ (Fk (Fk sN x1) x2) x4 x2) (TotJ (Fk sN x1) (recN x3 x4) x2) (* trecN p s b h *)
  | 33 => RJ (TotJ x1 x3 x2) (TotJ x1 x4 x2) (TotJ (Fk sB x1) (bcase x3 x4) x2) (* tbcase p s G H *)
  (* the old induction rule on recT, used by r100's examples, dropped from r101 on *)
  | 34 => RJ (EqJ sN (comp x1 m19.sucp) ('S2[x2, x1])) (EvJ x1 zero x3) (EqJ sN x1 (recT x3 x2)) (* indT f s u *)
  | _ => Lf
  end.

Fixpoint tagN (t : Combination) : option nat :=
  match t with Lf => Some 0 | Sm u => option_map S (tagN u) | _ => None end.
Definition ruleP (t P : Combination) : Combination :=
  match tagN t with
  | Some n => ruleN n (Lo P) (Lo (Ro P)) (Lo (Ro (Ro P))) (Lo (Ro (Ro (Ro P)))) (Lo (Ro (Ro (Ro (Ro P)))))
  | None => Lf
  end.

Ltac hj := cbn [holdsJ EqJ TotJ EvJ] in *.
Theorem ruleN_sound : forall n x1 x2 x3 x4 x5 p1 p2 J,
  ruleN n x1 x2 x3 x4 x5 = RJ p1 p2 J -> holdsJ p1 -> holdsJ p2 -> holdsJ J.
Proof.
  intros n x1 x2 x3 x4 x5 p1 p2 J H.
  destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]; cbn [ruleN RJ] in H; try discriminate H;
    injection H as <- <- <-; hj; intros H1 H2.
  - apply agreeS_refl.
  - apply agreeS_sym, H1.
  - exact (agreeS_trans _ _ _ _ H1 H2).
  - apply congSL_s, H1.
  - apply congSR_s, H1.
  - exact (pre_s _ _ _ _ _ H1 H2).
  - apply law0_s.
  - apply law1_s.
  - apply assoc_s.
  - apply sdist_s.
  - exact (kabs_s _ _ _ _ H1).
  - exact (fstpr_s _ _ _ _ H1).
  - exact (sndpr_s _ _ _ _ H1).
  - exact (etapr_s _ _ _ _ H1).
  - exact (unitK_s _ _ H1).
  - apply recN_zero_eq.
  - apply recN_succ_eq.
  - apply bcase_tt_eq.
  - apply bcase_ff_eq.
  - apply recTS_s.
  - exact (indN_unique _ _ _ _ H1 H2).
  - exact (bcase_unique _ _ _ _ H1 H2).
  - apply tot_I.
  - apply tot_fst.
  - apply tot_snd.
  - exact (tot_comp _ _ _ _ _ H1 H2).
  - exact (tot_pr _ _ _ _ _ H1 H2).
  - apply tot_K, vals_zero.
  - apply tot_K, vals_tt.
  - apply tot_K, vals_ff.
  - apply tot_K, vals_unit.
  - apply tot_sucp.
  - exact (tot_recN _ _ _ _ H1 H2).
  - exact (tot_bcase _ _ _ _ H1 H2).
  - exact (indT_s _ _ _ H1 H2).
Qed.

Lemma ruleP_sound : forall t P p1 p2 J, ruleP t P = RJ p1 p2 J -> holdsJ p1 -> holdsJ p2 -> holdsJ J.
Proof.
  intros t P p1 p2 J H. unfold ruleP in H. destruct (tagN t) as [n|]; [|discriminate].
  exact (ruleN_sound _ _ _ _ _ _ _ _ _ H).
Qed.

(** ** The checker, as a relation (no fuel) and as a function (fuel for runs) *)
Inductive chkR : Combination -> Combination -> Prop :=
| cR_triv : forall c, chkR c Lf
| cR_run : forall P cs v, Lo P @ Lo (Ro P) ==> v -> chkR (Fk Lf (Fk P cs)) (EvJ (Lo P) (Lo (Ro P)) v)
| cR_rule : forall t P c1 c2 p1 p2 J, ruleP t P = RJ p1 p2 J -> chkR c1 p1 -> chkR c2 p2 ->
    chkR (Fk (Sm t) (Fk P (Fk c1 c2))) J.

Theorem chkR_sound : forall c J, chkR c J -> holdsJ J.
Proof.
  intros c J H. induction H.
  - exact I.
  - exact H.
  - exact (ruleP_sound _ _ _ _ _ H IHchkR1 IHchkR2).
Qed.

Definition premOK (p r : Combination) : bool := match p with Lf => true | _ => ceq r p end.

Fixpoint chkS (d : nat) (c : Combination) : Combination :=
  match c with
  | Fk Lf (Fk P _) =>
      match runp d (Lo P @ Lo (Ro P)) with Some v => EvJ (Lo P) (Lo (Ro P)) v | None => Lf end
  | Fk (Sm t) (Fk P (Fk c1 c2)) =>
      match ruleP t P with
      | Fk (Fk p1 p2) J => if premOK p1 (chkS d c1) && premOK p2 (chkS d c2) then J else Lf
      | _ => Lf
      end
  | _ => Lf
  end.

Lemma premOK_chkR : forall p c r, premOK p r = true -> chkR c r -> chkR c p.
Proof.
  intros p c r H Hr. destruct p as [|u|u v]; [apply cR_triv| |];
  cbn [premOK] in H; apply ceq_true in H; subst; exact Hr.
Qed.

Theorem chkS_chkR : forall d c, chkR c (chkS d c).
Proof.
  intros d. fix IH 1. intros c.
  destruct c as [| |t b]; [apply cR_triv|apply cR_triv|].
  destruct t as [|t|t1 t2]; [|destruct b as [| |P cs]; [apply cR_triv|apply cR_triv|]|apply cR_triv].
  - destruct b as [| |P cs]; [apply cR_triv|apply cR_triv|]. cbn [chkS].
    destruct (runp d _) as [v|] eqn:E; [|apply cR_triv]. apply cR_run, (runp_sound _ _ _ E).
  - destruct cs as [| |c1 c2]; [cbn [chkS]; apply cR_triv|cbn [chkS]; apply cR_triv|]. cbn [chkS].
    destruct (ruleP t P) as [| |[| |p1 p2] J] eqn:E; try apply cR_triv.
    destruct (premOK p1 (chkS d c1)) eqn:E1; [|apply cR_triv].
    destruct (premOK p2 (chkS d c2)) eqn:E2; [|apply cR_triv]. cbn [andb].
    eapply cR_rule; [exact E|eapply premOK_chkR; [exact E1|apply IH]|eapply premOK_chkR; [exact E2|apply IH]].
Qed.

Theorem chkS_sound : forall d c, holdsJ (chkS d c).
Proof. intros d c. exact (chkR_sound _ _ (chkS_chkR d c)). Qed.

(** The form the examples use. *)
Corollary chkS_agree : forall d c s f g, chkS d c = EqJ s f g -> agreeS s f g.
Proof. intros d c s f g H. pose proof (chkS_sound d c) as K. rewrite H in K. exact K. Qed.
Corollary chkS_tot : forall d c s M s2, chkS d c = TotJ s M s2 -> totS s M s2.
Proof. intros d c s M s2 H. pose proof (chkS_sound d c) as K. rewrite H in K. exact K. Qed.

Definition r98_results := (ruleN_sound, chkR_sound, chkS_chkR, chkS_sound, chkS_agree, chkS_tot).
Print Assumptions r98_results.
