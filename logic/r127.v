(** * r127 (2026-12-06): semantic equality at numbers and booleans, proved sound
    directly.  As r126, but no certificates and no checker: the normaliser
    and the totality inference return programs and sorts, and each step is
    justified by the semantic content of the laws (r97, r98).
      - tinfS k s M = Some s2   ->  M maps values of s to values of s2;
      - nf k s e                agrees with e at s;
      - semantic_equal s f g    ->  f and g agree at s.
    semantic_equal normalises and compares; otherwise it inducts on numbers,
    the step taken from a recursion occurring in f or g, or splits a
    boolean; the argument is paired with a unit, x |-> x * (). *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness booleans department.
From BigStep Require lists identifiers functions.
From Meta Require m19.
From Reflect Require Import r1 r92 r97 r98 r99 r100 r101 r102.
Open Scope string_scope.

(** ** Views *)
Ltac vsplit H := repeat (match type of H with
  | context [match ?x with _ => _ end] =>
      lazymatch type of x with
      | Combination => destruct x
      | bool => let E := fresh "E" in destruct x eqn:E
      end
  end; try discriminate H).

Lemma viewOf_comp : forall e f g, viewOf e = VComp f g -> e = comp f g.
Proof. intros e f g H. unfold viewOf in H. vsplit H. all: injection H as <- <-; reflexivity. Qed.
Lemma viewOf_pr : forall e f g, viewOf e = VPr f g -> e = pr f g.
Proof.
  intros e f g H. unfold viewOf in H. vsplit H.
  all: injection H as <- <-; repeat match goal with E : ceq _ _ = true |- _ => apply ceq_true in E; subst end; reflexivity.
Qed.
Lemma viewOf_F3 : forall e X b h, viewOf e = VF3 X b h -> e = form3 X b h.
Proof.
  intros e X b h H. unfold viewOf in H. vsplit H.
  all: injection H as <- <- <-; repeat match goal with E : ceq _ _ = true |- _ => apply ceq_true in E; subst end; reflexivity.
Qed.
Lemma viewOf_K : forall e c, viewOf e = VK c -> e = 'K1 c.
Proof. intros e c H. unfold viewOf in H. vsplit H. all: injection H as <-; reflexivity. Qed.

Ltac ceqs := repeat match goal with
  | E : ceq _ _ = true |- _ => apply ceq_true in E; subst
  | E : (_ && _) = true |- _ => apply andb_true_iff in E as [? ?]
  | E : viewOf _ = VComp _ _ |- _ => apply viewOf_comp in E; subst
  | E : viewOf _ = VPr _ _ |- _ => apply viewOf_pr in E; subst
  | E : viewOf _ = VF3 _ _ _ |- _ => apply viewOf_F3 in E; subst
  | E : viewOf _ = VK _ |- _ => apply viewOf_K in E; subst
  end.

(** ** Totality inference *)
Definition recSort (X x p s2 : Combination) : option Combination :=
  if ceq X RN then (if ceq x sN then Some (Fk (Fk sN p) s2) else None)
  else if ceq X BC then (if ceq x sB then Some p else None)
  else None.

Fixpoint tinfS (k : nat) (s M : Combination) : option Combination :=
  match k with 0 => None | S k =>
  if ceq M 'I then Some s else
  if ceq M 'fst then match s with Fk s1 _ => Some s1 | _ => None end else
  if ceq M 'snd then match s with Fk _ s2 => Some s2 | _ => None end else
  if ceq M m19.sucp then (if ceq s sN then Some sN else None) else
  match viewOf M with
  | VK c => if ceq c zero then Some sN else if ceq c tt then Some sB else if ceq c ff then Some sB
            else if ceq c Lf then Some sU else None
  | VPr f g => match tinfS k s f, tinfS k s g with Some s1, Some s2 => Some (Fk s1 s2) | _, _ => None end
  | VComp f g => match tinfS k s g with Some s1 => tinfS k s1 f | None => None end
  | VF3 X b h =>
      match s with
      | Fk x p =>
          match tinfS k p b with
          | Some s2 =>
              match recSort X x p s2 with
              | Some hs => match tinfS k hs h with Some s3 => if ceq s3 s2 then Some s2 else None | None => None end
              | None => None end
          | None => None end
      | _ => None end
  | VAtom => None
  end end.

Lemma recSort_sound : forall X x p s2 hs b h,
  recSort X x p s2 = Some hs -> totS p b s2 -> totS hs h s2 -> totS (Fk x p) (form3 X b h) s2.
Proof.
  intros X x p s2 hs b h H Hb Hh. unfold recSort in H. vsplit H; injection H as <-; ceqs.
  - exact (tot_recN _ _ _ _ Hb Hh).
  - exact (tot_bcase _ _ _ _ Hb Hh).
Qed.

Theorem tinfS_sound : forall k s M s2, tinfS k s M = Some s2 -> totS s M s2.
Proof.
  induction k as [|k IH]; intros s M s2 H; [discriminate|]. cbn [tinfS] in H.
  destruct (ceq M 'I) eqn:E1; [ceqs; injection H as <-; apply tot_I|].
  destruct (ceq M 'fst) eqn:E2; [ceqs; destruct s; try discriminate; injection H as <-; apply tot_fst|].
  destruct (ceq M 'snd) eqn:E3; [ceqs; destruct s; try discriminate; injection H as <-; apply tot_snd|].
  destruct (ceq M m19.sucp) eqn:E4; [ceqs; vsplit H; ceqs; injection H as <-; apply tot_sucp|].
  destruct (viewOf M) as [f g|f g|X b h|c|] eqn:EV; ceqs; try discriminate.
  - destruct (tinfS k s g) as [s1|] eqn:Eg; [|discriminate].
    exact (tot_comp _ _ _ _ _ (IH _ _ _ H) (IH _ _ _ Eg)).
  - destruct (tinfS k s f) as [s1|] eqn:Ef; [|discriminate]. destruct (tinfS k s g) as [s3|] eqn:Eg; [|discriminate].
    injection H as <-. exact (tot_pr _ _ _ _ _ (IH _ _ _ Ef) (IH _ _ _ Eg)).
  - destruct s as [| |x p]; try discriminate.
    destruct (tinfS k p b) as [s3|] eqn:Eb; [|discriminate].
    destruct (recSort X x p s3) as [hs|] eqn:Er; [|discriminate].
    destruct (tinfS k hs h) as [s4|] eqn:Eh; [|discriminate].
    destruct (ceq s4 s3) eqn:E; [|discriminate]. injection H as <-. ceqs.
    exact (recSort_sound _ _ _ _ _ _ _ Er (IH _ _ _ Eb) (IH _ _ _ Eh)).
  - vsplit H; injection H as <-; ceqs; apply tot_K.
    all: first [apply vals_zero|apply vals_tt|apply vals_ff|apply vals_unit].
Qed.

(** ** The normaliser *)
Section NF.
Variable T : nat.  (* fuel for the totality inference *)

Fixpoint nf (k : nat) (s e : Combination) {struct k} : Combination :=
  match k with 0 => e | S k =>
  let e1 := match viewOf e with
    | VComp f g => let g' := nf k s g in
        match tinfS T s g' with Some s1 => comp (nf k s1 f) g' | None => comp f g' end
    | VPr f g => pr (nf k s f) (nf k s g)
    | _ => e
    end in
  match redex k s e1 with Some e2 => nf k s e2 | None => e1 end
  end
with redex (k : nat) (s e : Combination) {struct k} : option Combination :=
  match k with 0 => None | S k =>
  match tinfS T s e with
  | Some sU' => if ceq sU' sU && negb (ceq e ('K1 Lf)) then Some ('K1 Lf) else redex1 k s e
  | None => redex1 k s e
  end end
with redex1 (k : nat) (s e : Combination) {struct k} : option Combination :=
  match k with 0 => None | S k =>
  match viewOf e with
  | VComp f g =>
      if ceq f 'I then Some g else
      if ceq g 'I then Some f else
      match viewOf f, viewOf g with
      | VComp f1 f2, _ => Some (comp f1 (comp f2 g))
      | VPr f1 f2, _ => Some (pr (comp f1 g) (comp f2 g))
      | VK c, _ => match tinfS T s g with Some _ => Some ('K1 c) | None => None end
      | _, VPr a b =>
          if ceq f 'fst then option_map (fun _ => a) (tinfS T s b) else
          if ceq f 'snd then option_map (fun _ => b) (tinfS T s a) else
          match viewOf f with
          | VF3 X b0 h => recstep k s X b0 h a b
          | _ => None end
      | _, _ => None
      end
  | VPr a b =>
      match viewOf a, viewOf b with
      | VComp fa M, VComp sb M' =>
          if ceq fa 'fst && ceq sb 'snd && ceq M M' then
            match tinfS T s M with Some (Fk _ _) => Some M | _ => None end
          else None
      | _, _ => None
      end
  | _ => None
  end end
(* comp (form3 X b0 h) (pr a Q), X a recursor, a a constructor form *)
with recstep (k : nat) (s X b0 h a Q : Combination) {struct k} : option Combination :=
  match k with 0 => None | S k =>
  match tinfS T s Q with None => None | Some p =>
  let R := form3 X b0 h in
  match viewOf a with
  | VK c =>
      if ceq (nf k s (comp (at0 c) Q)) (pr ('K1 c) Q) then
        if (ceq X RN && ceq c zero) || (ceq X BC && ceq c tt) then Some (comp b0 Q)
        else if ceq X BC && ceq c ff then Some (comp h Q) else None
      else None
  | VComp con X0 =>
      match tinfS T s (pr X0 Q) with None => None | Some sXQ =>
      if ceq X RN && ceq con m19.sucp && ceq sXQ (Fk sN p)
         && ceq (nf k s (comp stepNm (pr X0 Q))) (pr (comp m19.sucp X0) Q)
      then Some (comp (comp h (withI R)) (pr X0 Q)) else None
      end
  | _ => None
  end end end.

(** ** Soundness of the normaliser *)
Local Notation AG := agreeS.
Lemma ag_trans : forall s f g h, AG s f g -> AG s g h -> AG s f h. Proof. exact agreeS_trans. Qed.
Lemma ag_sym : forall s f g, AG s f g -> AG s g f. Proof. exact agreeS_sym. Qed.
Lemma ag_compR : forall s f g g', AG s g g' -> AG s (comp f g) (comp f g').
Proof. intros. unfold comp. apply congSR_s. assumption. Qed.
Lemma ag_pr : forall s f f' g g', AG s f f' -> AG s g g' -> AG s (pr f g) (pr f' g').
Proof.
  intros s f f' g g' Hf Hg. unfold pr. eapply ag_trans; [apply congSR_s, Hg|]. apply congSL_s, congSR_s, Hf.
Qed.
Lemma ag_dist : forall s f1 f2 g, AG s (comp (pr f1 f2) g) (pr (comp f1 g) (comp f2 g)).
Proof.
  intros s f1 f2 g a _ w. rewrite comp_iff, pr_iff. split.
  - intros (v & Hv & Hw). apply pr_iff in Hw as (x & y & Hx & Hy & ->).
    exists x, y. split; [apply comp_iff; eauto|split; [apply comp_iff; eauto|reflexivity]].
  - intros (x & y & Hx & Hy & ->). apply comp_iff in Hx as (v & Hv & Hx). apply comp_iff in Hy as (v' & Hv' & Hy).
    pose proof (eval_deterministic _ _ Hv _ Hv') as <-. exists v. split; [exact Hv|apply pr_iff; eauto].
Qed.

Definition nf_ok (k : nat) : Prop :=
  (forall s e, AG s e (nf k s e)) /\
  (forall s e e', redex k s e = Some e' -> AG s e e') /\
  (forall s e e', redex1 k s e = Some e' -> AG s e e') /\
  (forall s X b0 h a Q e', recstep k s X b0 h a Q = Some e' -> AG s (comp (form3 X b0 h) (pr a Q)) e').

Ltac nfeq := match goal with E : ceq (nf _ _ _) _ = true |- _ => apply ceq_true in E end.

Lemma nf_ok_all : forall k, nf_ok k.
Proof.
  induction k as [|k (IHn & IHr & IHr1 & IHs)].
  { split; [intros; cbn; apply agreeS_refl|split; [discriminate|split; discriminate]]. }
  (* recstep at S k *)
  assert (HS : forall s X b0 h a Q e', recstep (S k) s X b0 h a Q = Some e' -> AG s (comp (form3 X b0 h) (pr a Q)) e').
  { intros s X b0 h a Q e' H. cbn [recstep] in H.
    destruct (tinfS T s Q) as [p|] eqn:EQ; [|discriminate]. apply tinfS_sound in EQ.
    destruct (viewOf a) as [con X0|f g|X1 b1 h1|c|] eqn:Ea; cbv beta iota zeta in H; try discriminate.
    - apply viewOf_comp in Ea; subst a.
      destruct (tinfS T s (pr X0 Q)) as [sXQ|] eqn:EXQ; [|discriminate]. apply tinfS_sound in EXQ.
      destruct (ceq X RN && ceq con m19.sucp && ceq sXQ (Fk sN p)
         && ceq (nf k s (comp stepNm (pr X0 Q))) (pr (comp m19.sucp X0) Q)) eqn:C1.
      + injection H as <-. repeat (apply andb_true_iff in C1 as [C1 ?]). nfeq. ceqs.
        assert (H1 : AG s (comp stepNm (pr X0 Q)) (pr (comp m19.sucp X0) Q)) by
          (match goal with E : nf _ _ _ = _ |- _ => rewrite <- E end; apply IHn).
        eapply ag_trans; [apply ag_sym, ag_compR, H1|].
        eapply ag_trans; [apply ag_sym, assoc_s|]. exact (pre_s _ _ _ _ _ (recN_succ_eq p b0 h) EXQ).
      + discriminate.
    - apply viewOf_K in Ea; subst a.
      destruct (ceq (nf k s (comp (at0 c) Q)) (pr ('K1 c) Q)) eqn:Cn; [|discriminate]. apply ceq_true in Cn.
      assert (Hm : AG s (comp (form3 X b0 h) (pr ('K1 c) Q)) (comp (comp (form3 X b0 h) (at0 c)) Q)).
      { assert (H1 : AG s (comp (at0 c) Q) (pr ('K1 c) Q)) by (rewrite <- Cn; apply IHn).
        eapply ag_trans; [apply ag_sym, ag_compR, H1|]. apply ag_sym, assoc_s. }
      destruct ((ceq X RN && ceq c zero) || (ceq X BC && ceq c tt)) eqn:C1.
      + injection H as <-. eapply ag_trans; [exact Hm|].
        apply orb_true_iff in C1 as [C1|C1]; ceqs.
        * exact (pre_s _ _ _ _ _ (recN_zero_eq p b0 h) EQ).
        * exact (pre_s _ _ _ _ _ (bcase_tt_eq p b0 h) EQ).
      + destruct (ceq X BC && ceq c ff) eqn:C2; [|discriminate]. injection H as <-. ceqs.
        eapply ag_trans; [exact Hm|]. exact (pre_s _ _ _ _ _ (bcase_ff_eq p b0 h) EQ). }
  (* redex1 at S k *)
  assert (HR1 : forall s e e', redex1 (S k) s e = Some e' -> AG s e e').
  { intros s e e' H. cbn [redex1] in H.
    destruct (viewOf e) as [f g|a b|X b h|c|] eqn:Ee; cbv beta iota zeta in H; try discriminate.
    - apply viewOf_comp in Ee; subst e.
      destruct (ceq f 'I) eqn:E1; [apply ceq_true in E1; subst; injection H as <-; apply law1_s|].
      destruct (ceq g 'I) eqn:E2; [apply ceq_true in E2; subst; injection H as <-; apply law0_s|].
      assert (FS : forall a b, g = pr a b ->
        (if ceq f 'fst then option_map (fun _ => a) (tinfS T s b) else
         if ceq f 'snd then option_map (fun _ => b) (tinfS T s a) else
         match viewOf f with VF3 X b0 h => recstep k s X b0 h a b | _ => None end) = Some e' ->
        AG s (comp f g) e').
      { intros a b -> H'. destruct (ceq f 'fst) eqn:F1.
        - apply ceq_true in F1; subst f. destruct (tinfS T s b) as [s2|] eqn:Eb; [|discriminate].
          injection H' as <-. exact (fstpr_s _ _ _ _ (tinfS_sound _ _ _ _ Eb)).
        - destruct (ceq f 'snd) eqn:F2.
          + apply ceq_true in F2; subst f. destruct (tinfS T s a) as [s2|] eqn:Ea; [|discriminate].
            injection H' as <-. exact (sndpr_s _ _ _ _ (tinfS_sound _ _ _ _ Ea)).
          + destruct (viewOf f) as [| |X b0 h| |] eqn:Ef; try discriminate.
            apply viewOf_F3 in Ef; subst f. exact (IHs _ _ _ _ _ _ _ H'). }
      destruct (viewOf f) as [f1 f2|f1 f2|X b0 h|c|] eqn:Ef; cbv beta iota zeta in H.
      + apply viewOf_comp in Ef; subst f. injection H as <-. apply assoc_s.
      + apply viewOf_pr in Ef; subst f. injection H as <-. apply ag_dist.
      + destruct (viewOf g) as [g1 g2|a b|X1 b1 h1|c1|] eqn:Eg; cbv beta iota zeta in H; try discriminate.
        apply viewOf_pr in Eg. apply (FS a b Eg). cbv beta iota zeta. exact H.
      + apply viewOf_K in Ef; subst f. destruct (tinfS T s g) as [s2|] eqn:Eg; [|discriminate].
        injection H as <-. exact (kabs_s _ _ _ _ (tinfS_sound _ _ _ _ Eg)).
      + destruct (viewOf g) as [g1 g2|a b|X1 b1 h1|c1|] eqn:Eg; cbv beta iota zeta in H; try discriminate.
        apply viewOf_pr in Eg. apply (FS a b Eg). cbv beta iota zeta. exact H.
    - apply viewOf_pr in Ee; subst e.
      destruct (viewOf a) as [fa M|? ?|? ? ?|?|] eqn:Ea; cbv beta iota zeta in H; try discriminate.
      destruct (viewOf b) as [sb M'|? ?|? ? ?|?|] eqn:Eb; cbv beta iota zeta in H; try discriminate.
      apply viewOf_comp in Ea; apply viewOf_comp in Eb; subst a b.
      destruct (ceq fa 'fst && ceq sb 'snd && ceq M M') eqn:C; [|discriminate]. ceqs.
      destruct (tinfS T s M') as [[| |s1 s2]|] eqn:EM; try discriminate. injection H as <-.
      exact (etapr_s _ _ _ _ (tinfS_sound _ _ _ _ EM)). }
  (* redex at S k *)
  assert (HR : forall s e e', redex (S k) s e = Some e' -> AG s e e').
  { intros s e e' H. cbn [redex] in H.
    destruct (tinfS T s e) as [sU'|] eqn:Et; [|exact (IHr1 _ _ _ H)].
    destruct (ceq sU' sU && negb (ceq e ('K1 Lf))) eqn:C; [|exact (IHr1 _ _ _ H)].
    injection H as <-. apply andb_true_iff in C as [C _]. apply ceq_true in C; subst.
    exact (unitK_s _ _ (tinfS_sound _ _ _ _ Et)). }
  (* nf at S k *)
  assert (HN : forall s e, AG s e (nf (S k) s e)).
  { intros s e. cbn [nf].
    assert (H1 : AG s e (match viewOf e with
      | VComp f g => let g' := nf k s g in
          match tinfS T s g' with Some s1 => comp (nf k s1 f) g' | None => comp f g' end
      | VPr f g => pr (nf k s f) (nf k s g)
      | _ => e end)).
    { destruct (viewOf e) as [f g|f g| | |] eqn:Ee; try apply agreeS_refl.
      - apply viewOf_comp in Ee; subst e. cbv zeta.
        assert (Hg : AG s (comp f g) (comp f (nf k s g))) by apply ag_compR, IHn.
        destruct (tinfS T s (nf k s g)) as [s1|] eqn:Et; [|exact Hg].
        eapply ag_trans; [exact Hg|]. exact (pre_s _ _ _ _ _ (IHn s1 f) (tinfS_sound _ _ _ _ Et)).
      - apply viewOf_pr in Ee; subst e. apply ag_pr; apply IHn. }
    destruct (redex k s _) as [e2|] eqn:Er; [|exact H1].
    eapply ag_trans; [exact H1|]. eapply ag_trans; [exact (IHr _ _ _ Er)|]. apply IHn. }
  split; [exact HN|split; [exact HR|split; [exact HR1|exact HS]]].
Qed.

End NF.

Theorem nf_sound : forall T k s e, agreeS s e (nf T k s e).
Proof. intros T k. apply (nf_ok_all T k). Qed.

(** ** semantic_equal *)
Section SE.
Variables T Kf : nat.  (* fuels: totality inference, normalisation *)
Definition nfs := nf T Kf.
Definition eqb (s f g : Combination) : bool := ceq (nfs s f) (nfs s g).

(* induction on numbers: f and g both equal recN b h at Fk sN p *)
Definition stepN_ok (p f h : Combination) : bool :=
  ceq (nfs (Fk sN p) (comp f stepNm)) (nfs (Fk sN p) (comp h (withI f))).
Definition indN_ok (p f g h : Combination) : bool :=
  eqb p (comp f (at0 zero)) (comp g (at0 zero)) && stepN_ok p f h && stepN_ok p g h.
(* boolean case *)
Definition bcase_ok (p f g : Combination) : bool :=
  eqb p (comp f (at0 tt)) (comp g (at0 tt)) && eqb p (comp f (at0 ff)) (comp g (at0 ff)).

Fixpoint recs (n : nat) (e : Combination) : list (Combination * Combination * Combination) :=
  match n with 0 => [] | S n =>
  match viewOf e with
  | VF3 X b h => (X, b, h) :: recs n b ++ recs n h
  | VComp f g | VPr f g => recs n f ++ recs n g
  | _ => []
  end end.

(* f = g at Fk s0 p *)
Definition attempt (s0 p f g : Combination) : bool :=
  eqb (Fk s0 p) f g ||
  match s0 with
  | Lf => existsb (fun '(X, _, h) => ceq X RN && indN_ok p f g h) (recs 20 f ++ recs 20 g)
  | Sm Lf => bcase_ok p f g
  | _ => false
  end.

(* at a bare sort s, through x |-> x * () *)
Definition unitJ : Combination := pr 'I ('K1 Lf).
Definition via (s f g : Combination) : bool :=
  match tinfS T s unitJ with
  | Some s' => ceq s' (Fk s sU) && eqb s f (comp (comp f 'fst) unitJ) && eqb s (comp (comp g 'fst) unitJ) g
               && attempt s sU (comp f 'fst) (comp g 'fst)
  | None => false
  end.

Definition se_gen (s f g : Combination) : bool := eqb s f g || via s f g.

(** ** Soundness, directly *)
Lemma nfs_sound : forall s e, agreeS s e (nfs s e).
Proof. intros s e. exact (nf_sound T Kf s e). Qed.
Lemma eqb_sound : forall s f g, eqb s f g = true -> agreeS s f g.
Proof.
  intros s f g H. apply ceq_true in H.
  apply (agreeS_trans s f (nfs s f) g (nfs_sound s f)). rewrite H. apply agreeS_sym, nfs_sound.
Qed.
Lemma stepN_sound : forall p f h, stepN_ok p f h = true ->
  agreeS (Fk sN p) (comp f stepNm) (comp h (withI f)).
Proof. intros p f h H. exact (eqb_sound _ _ _ H). Qed.
Lemma indN_sound : forall p f g h, indN_ok p f g h = true -> agreeS (Fk sN p) f g.
Proof.
  intros p f g h H. unfold indN_ok in H. apply andb_true_iff in H as [H Hg]. apply andb_true_iff in H as [Hb Hf].
  apply ceq_true in Hb.
  pose proof (indN_unique p f (nfs p (comp f (at0 zero))) h (nfs_sound p (comp f (at0 zero))) (stepN_sound _ _ _ Hf)) as E1.
  pose proof (indN_unique p g (nfs p (comp g (at0 zero))) h (nfs_sound p (comp g (at0 zero))) (stepN_sound _ _ _ Hg)) as E2.
  rewrite Hb in E1. exact (agreeS_trans _ _ _ _ E1 (agreeS_sym _ _ _ E2)).
Qed.
Lemma bcase_sound : forall p f g, bcase_ok p f g = true -> agreeS (Fk sB p) f g.
Proof.
  intros p f g H. unfold bcase_ok in H. apply andb_true_iff in H as [Ht Hf].
  apply ceq_true in Ht. apply ceq_true in Hf.
  pose proof (bcase_unique p f _ _ (nfs_sound p (comp f (at0 tt))) (nfs_sound p (comp f (at0 ff)))) as E1.
  pose proof (bcase_unique p g _ _ (nfs_sound p (comp g (at0 tt))) (nfs_sound p (comp g (at0 ff)))) as E2.
  rewrite Ht, Hf in E1. exact (agreeS_trans _ _ _ _ E1 (agreeS_sym _ _ _ E2)).
Qed.
Lemma attempt_sound : forall s0 p f g, attempt s0 p f g = true -> agreeS (Fk s0 p) f g.
Proof.
  intros s0 p f g H. unfold attempt in H. apply orb_true_iff in H as [H|H]; [exact (eqb_sound _ _ _ H)|].
  destruct s0 as [|u|u1 u2]; [|destruct u as [|v|v1 v2]|]; try discriminate.
  - apply existsb_exists in H as [[[X b] h] [_ H]]. apply andb_true_iff in H as [_ H]. exact (indN_sound _ _ _ _ H).
  - exact (bcase_sound _ _ _ H).
Qed.
Lemma via_sound : forall s f g, via s f g = true -> agreeS s f g.
Proof.
  intros s f g H. unfold via in H. destruct (tinfS T s unitJ) as [s'|] eqn:EJ; [|discriminate].
  apply andb_true_iff in H as [H HA]. apply andb_true_iff in H as [H H2]. apply andb_true_iff in H as [H1 H0].
  apply ceq_true in H1. subst s'. apply tinfS_sound in EJ.
  pose proof (pre_s _ _ _ _ _ (attempt_sound _ _ _ _ HA) EJ) as HP.
  eapply agreeS_trans; [exact (eqb_sound _ _ _ H0)|]. eapply agreeS_trans; [exact HP|]. exact (eqb_sound _ _ _ H2).
Qed.

Theorem se_gen_sound : forall s f g, se_gen s f g = true -> agreeS s f g.
Proof.
  intros s f g H. apply orb_true_iff in H as [H|H]; [exact (eqb_sound _ _ _ H)|exact (via_sound _ _ _ H)].
Qed.
End SE.

Definition semantic_equal (s f g : Combination) : bool := se_gen fuelT 60 s f g.
Theorem semantic_equal_sound : forall s f g, semantic_equal s f g = true -> agreeS s f g.
Proof. intros s f g. exact (se_gen_sound fuelT 60 s f g). Qed.

(** ** Examples at the two sorts, and a refusal *)
Lemma x_plus_0_check : semantic_equal sN 'I plus0N = true.
Proof. vm_compute. reflexivity. Qed.
Theorem x_plus_0_by_semantic_equal : agreeS sN 'I plus0N.
Proof. exact (semantic_equal_sound _ _ _ x_plus_0_check). Qed.

Lemma not_not_check : semantic_equal sB (comp notB notB) 'I = true.
Proof. vm_compute. reflexivity. Qed.
Theorem not_not_by_semantic_equal : agreeS sB (comp notB notB) 'I.
Proof. exact (semantic_equal_sound _ _ _ not_not_check). Qed.

Lemma plus0_succ_refused : semantic_equal sN plus0N m19.sucp = false.
Proof. vm_compute. reflexivity. Qed.
(** m + n = n + m needs a lemma: plusP is a recursion on the first of a pair of numbers. *)
Lemma plus_comm_refused : semantic_equal (Fk sN sN) plusP (comp plusP (pr 'snd 'fst)) = false.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions semantic_equal_sound.
Print Assumptions x_plus_0_by_semantic_equal.
Print Assumptions not_not_by_semantic_equal.
Print Assumptions plus_comm_refused.
