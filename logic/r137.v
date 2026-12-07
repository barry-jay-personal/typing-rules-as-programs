(** * r137 (2026-12-06): theorems that hold a VALUE of type Prop (r136) beside their certificate.
      ThmP = label[thmP_nm],  thmP_nm = Sm^138 Lf,
      a theorem: thmP_of J c = tagged[sg (Fk (prop_of J) c), thmP_nm].
    Carrier choice: a pair carrier (prop_of J) '* (sg c) would have type Prop_ '* Sg c, which
    forgets J, so no guard could relate c to the proposition.  The carrier is therefore the
    singleton of the raw pair Fk (prop_of J) c, whose type Sg (Fk (prop_of J) c) keeps both;
    the guard admits it when the first component is a Prop value (it equals prop_of J for the J
    read from it, and validJ J) and chkS4 c = J.  So "the first component of a theorem has type
    Prop" is a theorem (ThmP_holds_O), and conclP is a projection. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans department divergence.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require Import r1 r92 r97 r98 r99 r101 r103 r104 r108 r109 r110 r111 r119 r120 r121 r122 r125 r133 r134 r135 r136.
From Reflect Require r89 r91 r102 r132.
Open Scope string_scope.

Local Notation Lo := BigStep.functions.left_of.
Local Notation Ro := BigStep.functions.right_of.
Local Notation get_s := BigStep.updates.get_s.
Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].
Local Ltac detx := repeat match goal with
  H1 : ?e ==> ?x, H2 : ?e ==> ?y |- _ =>
    tryif constr_eq x y then fail else
    (pose proof (eval_deterministic _ _ H1 _ H2) as ?E; clear H2;
     first [discriminate E | injection E as ?E; subst | subst])
  end.
Local Ltac sp2 H := destruct (appl_inv _ _ _ _ H) as (? & ? & ?); clear H.

Local Opaque equal chkSF4 chkHF get_par get_l get_r get_s extQ4_1 subF sg_read get_label get_tagged cdither validJQ.

(** ** The type *)
Definition thmP_nm : Combination := Nat.iter 138 Sm Lf.
Definition ThmP : Combination := 'label[thmP_nm].
Definition thmP_of (J c : Combination) : Combination := 'tagged[sg (Fk (prop_of J) c), thmP_nm].

(** Reading J from a Prop value p = prop_of J by projections (total), and rebuilding prop_of J. *)
Definition Jp (p : Combination) : Combination := Ro (Ro (Ro (Ro (Ro (BigStep.updates.stem_of (Lo p)))))).
Lemma Jp_prop : forall J, Jp (prop_of J) = J. Proof. reflexivity. Qed.
Definition jP : Combination := comp get_r (comp get_r (comp get_r (comp get_r (comp get_r (comp get_s get_l))))).
Lemma jP_ok : forall p, jP @ p ==> Jp p.
Proof.
  intros p. unfold jP, Jp. pose proof (get_l_spec p) as A. pose proof (BigStep.updates.get_s_spec (Lo p)) as B.
  set (b := BigStep.updates.stem_of (Lo p)).
  assert (B' : get_s @ Lo p ==> b) by (unfold b; destruct (Lo p); exact B).
  pose proof (get_r_spec b) as C1. pose proof (get_r_spec (Ro b)) as C2. pose proof (get_r_spec (Ro (Ro b))) as C3.
  pose proof (get_r_spec (Ro (Ro (Ro b)))) as C4. pose proof (get_r_spec (Ro (Ro (Ro (Ro b))))) as C5.
  unfold comp. run.
Qed.

Definition mkP : Combination := Eval cbv -[sg_nm prop_nm] in to_tree (star "J"
  (BigStep.updates.tagger_t (Val prop_nm) @@ (BigStep.updates.tagger_t (fk (Val sg_nm) (Ref "J")) @@ Val 'K))).
Lemma mkP_ok : forall J, mkP @ J ==> prop_of J.
Proof. intros J. unfold mkP, prop_of, sg. run. Qed.

Definition andT : Combination := Eval cbv in to_tree (star "a" (star "b" (Ref "a" @@ Ref "b" @@ Val 'KI))).
Lemma andT_ok : forall a b, andT @ bt a @r bt b ==> bt (a && b).
Proof. intros [|] [|]; cbn [bt andb]; unfold andT; evaluate. Qed.

(** the check on a raw pair X = Fk p c: p = prop_of (Jp p), chkS4 c = Jp p, validJ (Jp p) *)
Definition jX : Combination := comp jP get_l.
Definition coreP : Combination :=
  'S2['S2['K1 andT, 'S2['S2['K1 equal, get_l], comp mkP jX]],
      'S2['S2['K1 andT, 'S2['S2['K1 equal, comp chkSF4 get_r], jX]], comp validJQ jX]].
Definition coreV (X : Combination) : bool :=
  (if combination_eq_dec (Lo X) (prop_of (Jp (Lo X))) then true else false) &&
  ((if combination_eq_dec (chkS4 (Ro X)) (Jp (Lo X)) then true else false) && validJ (Jp (Lo X))).

Lemma coreP_ok : forall X, coreP @ X ==> bt (coreV X).
Proof.
  intros X. unfold coreV. set (J := Jp (Lo X)).
  assert (HJ : jX @ X ==> J) by (unfold jX; apply comp_iff; eexists; split; [apply get_l_spec|apply jP_ok]).
  assert (HP : comp mkP jX @ X ==> prop_of J) by (apply comp_iff; eexists; split; [exact HJ|apply mkP_ok]).
  assert (HC : comp chkSF4 get_r @ X ==> chkS4 (Ro X))
    by (apply comp_iff; eexists; split; [apply get_r_spec|apply chkSF4_ok]).
  assert (HV : comp validJQ jX @ X ==> bt (validJ J)) by (apply comp_iff; eexists; split; [exact HJ|apply validJQ_ok]).
  pose proof (get_l_spec X) as HL.
  pose proof (equal_bt (Lo X) (prop_of J)) as E1. sp2 E1.
  pose proof (equal_bt (chkS4 (Ro X)) J) as E2. sp2 E2.
  pose proof (andT_ok (if combination_eq_dec (chkS4 (Ro X)) J then true else false) (validJ J)) as A2. sp2 A2.
  pose proof (andT_ok (if combination_eq_dec (Lo X) (prop_of J) then true else false)
     ((if combination_eq_dec (chkS4 (Ro X)) J then true else false) && validJ J)) as A1. sp2 A1.
  unfold coreP. run.
Qed.

Lemma coreV_true : forall p c, coreV (Fk p c) = true -> exists J, p = prop_of J /\ chkS4 c = J /\ validJ J = true.
Proof.
  intros p c H. unfold coreV in H. cbn [Lo Ro] in H.
  destruct (combination_eq_dec p _) as [E1|]; [|discriminate H].
  destruct (combination_eq_dec (chkS4 c) _) as [E2|]; [|discriminate H].
  cbn [andb] in H. exists (Jp p). split; [exact E1|split; [exact E2|exact H]].
Qed.
Lemma coreV_prop : forall J c, chkS4 c = J -> validJ J = true -> coreV (Fk (prop_of J) c) = true.
Proof.
  intros J c HJ V. unfold coreV. cbn [Lo Ro]. rewrite Jp_prop, HJ, V.
  destruct (combination_eq_dec _ _) as [_|n]; [|contradiction n; reflexivity].
  destruct (combination_eq_dec _ _) as [_|n]; [reflexivity|contradiction n; reflexivity].
Qed.

Local Opaque coreP.
Definition thmP_guard : Combination := Eval cbv -[coreP get_label get_par sg_nm] in to_tree (star "F"
  (''onStem1 (star "m" (''onStem1 (Val coreP) @@ (Val (get_par sg_nm) @@ Ref "m")))
   @@ (Val get_label @@ Ref "F"))).
Definition D_ThmP : Combination := thmP_guard '* thm_elim.

Lemma thmP_guard_hit : forall J c, chkS4 c = J -> validJ J = true -> thmP_guard @ Sg (Fk (prop_of J) c) ==> 'K.
Proof.
  intros J c HJ V.
  pose proof (get_label_spec (Sg (Fk (prop_of J) c))) as K1; cbn [label_of opt Sg] in K1.
  pose proof (get_par_spec sg_nm (Fk sg_nm (Fk (prop_of J) c))) as K2; cbn [par_of] in K2.
  destruct (combination_eq_dec sg_nm sg_nm) as [_|C]; [|contradiction]; cbn [opt] in K2.
  pose proof (coreP_ok (Fk (prop_of J) c)) as K3. rewrite (coreV_prop J c HJ V) in K3. cbn [bt] in K3.
  unfold thmP_guard, Sg; run.
Qed.

Local Ltac refute H := unfold thmP_guard in H; repeat (crunch; detx).
Lemma thmP_guard_inv : forall F, thmP_guard @ F ==> 'K ->
  exists J c, F = Sg (Fk (prop_of J) c) /\ chkS4 c = J /\ validJ J = true.
Proof.
  intros F H.
  pose proof (get_label_spec F) as K1.
  destruct (label_of F) as [m|] eqn:EL; cbn [opt] in K1; [|refute H].
  apply label_of_some in EL. subst F.
  pose proof (get_par_spec sg_nm m) as K2.
  destruct (par_of sg_nm m) as [X|] eqn:EP; cbn [opt] in K2; [|refute H].
  apply par_of_some in EP. subst m.
  pose proof (coreP_ok X) as K3. destruct (coreV X) eqn:CV; cbn [bt] in K3; [|refute H].
  destruct X as [|u|p c]; [discriminate CV|discriminate CV|].
  destruct (coreV_true p c CV) as [J [-> [HJ V]]]. exists J, c. split; [reflexivity|split; assumption].
Qed.

Theorem thmP_decl_sound : forall O, decl_sound O thmP_nm D_ThmP.
Proof.
  intros O. apply decl_sound_by_typing_values. intros C U V _ HE.
  exfalso. exact (thm_elim_refuses _ _ _ _ _ HE).
Qed.

Definition declares_ThmP (O : Combination) : Prop := O @ thmP_nm @r tp O ==> Sm D_ThmP.

Section ThmPO.
Variable O : Combination.
Hypothesis HT : declares_ThmP O.
Hypothesis HS : declares_Sg O.
Hypothesis HP : declares_Prop O.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

(** Every theorem holds a Prop value prop_of J and a certificate c of J; J holds. *)
Theorem ThmP_holds_O : forall v, v : ThmP ->
  exists J c, v = thmP_of J c /\ prop_of J : Prop_ /\ chkS4 c = J /\ holdsJ J /\ validJ J = true.
Proof.
  intros v H. destruct (no_junk O v _ H) as [x [F [D [-> [Hx [HD HG]]]]]].
  pose proof (eval_deterministic _ _ HD _ HT) as E. injection E as ->.
  destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [g [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  destruct (thmP_guard_inv _ HG') as [J [c [-> [HJ V]]]].
  pose proof (sg_value O HS x _ Hx) as ->.
  exists J, c. split; [reflexivity|]. split; [exact (Prop_intro_O O HP HS J V)|]. split; [exact HJ|].
  split; [|exact V].
  destruct (chkR4_sound _ _ (chkS4_chkR4 c)) as [E|[K _]]; [rewrite HJ in E; rewrite E in V; discriminate V|].
  rewrite <- HJ. exact K.
Qed.

Theorem ThmP_intro_O : forall J c, chkS4 c = J -> validJ J = true -> thmP_of J c : ThmP.
Proof.
  intros J c HJ V. apply (infer_tag O (sg (Fk (prop_of J) c)) thmP_nm (Sg (Fk (prop_of J) c)) D_ThmP).
  - apply sg_typed_one, HS.
  - exact HT.
  - eapply BigStep.typing.app2; [apply guard_of_pair|]. apply thmP_guard_hit; assumption.
Qed.

Theorem forged_ThmP_has_no_type : forall J c, chkS4 c <> J -> ~ thmP_of J c : ThmP.
Proof.
  intros J c Hne H. destruct (ThmP_holds_O _ H) as [J' [c' [E [_ [Hc _]]]]].
  unfold thmP_of, prop_of in E. injection E as E1 E2. subst. exact (Hne eq_refl).
Qed.
End ThmPO.

Local Opaque jP mkP.

(** ** rule2P and rule0P: as r135, reading J_i from inside the stored Prop values *)
Definition gR2P : Combination := Eval cbv -[chkHF sg_read get_r get_l get_s jP mkP thmP_nm sg_nm sgtab] in
  to_tree (star "a"
   ((star "X" (star "p" (star "q"
      ((star "X1" (star "X2"
        ((star "t" (star "P"
          ((star "R"
             (Ref "R" ''* (BigStep.updates.tagger_t (Val thmP_nm)
                  @@ (BigStep.updates.tagger_t (fk (Val sg_nm)
                        (fk (Val mkP @@ Ref "R") (fk (sm (Ref "t")) (fk (Ref "P")
                            (fk (Val get_r @@ Ref "X1") (Val get_r @@ Ref "X2"))))))
                      @@ Val 'K))))
           @@ (Val chkHF @@ fk (Val sg_read @@ (Val ('K1 sgtab) @@ Ref "t"))
                 (fk (fk (Val jP @@ (Val get_l @@ Ref "X1")) (fk (Val jP @@ (Val get_l @@ Ref "X2")) (Val Lf)))
                     (fk (sm (Ref "t")) (fk (Ref "P") (fk (Val (hole 0)) (Val (hole 1))))))))))
         @@ (Val get_l @@ Ref "X") @@ (Val get_r @@ Ref "X"))))
       @@ CVt (Ref "p") @@ CVt (Ref "q")))))
    @@ (Val sg_read @@ (Val 'fst @@ Ref "a")) @@ (Val 'fst @@ (Val 'snd @@ Ref "a")) @@ (Val 'snd @@ (Val 'snd @@ Ref "a")))).

Lemma gR2P_eval : forall X J1 c1 J2 c2,
  gR2P @ (sg X '* (thmP_of J1 c1 '* thmP_of J2 c2)) ==> (rv X J1 J2 '* thmP_of (rv X J1 J2) (node X c1 c2)).
Proof.
  intros X J1 c1 J2 c2. rewrite <- (verd_node X J1 J2).
  set (v := thmP_of J1 c1 '* thmP_of J2 c2).
  pose proof (fst_pair (sg X) v) as F1. pose proof (snd_pair (sg X) v) as F2.
  pose proof (fst_pair (thmP_of J1 c1) (thmP_of J2 c2)) as F3.
  pose proof (snd_pair (thmP_of J1 c1) (thmP_of J2 c2)) as F4.
  unfold v in *.
  pose proof (sg_read_ok X) as D0.
  destruct (tagged_CV (Fk (prop_of J1) c1) thmP_nm) as (e1 & f1 & d1 & V1 & V2 & V3 & V4).
  destruct (tagged_CV (Fk (prop_of J2) c2) thmP_nm) as (e2 & f2 & d2 & W1 & W2 & W3 & W4).
  pose proof (get_l_spec (Fk (prop_of J1) c1)) as A1. pose proof (get_r_spec (Fk (prop_of J1) c1)) as B1.
  pose proof (get_l_spec (Fk (prop_of J2) c2)) as A2. pose proof (get_r_spec (Fk (prop_of J2) c2)) as B2.
  pose proof (jP_ok (prop_of J1)) as P1. pose proof (jP_ok (prop_of J2)) as P2. rewrite Jp_prop in P1, P2.
  pose proof (get_l_spec X) as A0. pose proof (get_r_spec X) as B0.
  cbn [Lo Ro] in A1, B1, A2, B2.
  pose proof sgtab_read as T.
  pose proof (chkHF_ok tableT4 (L2 J1 J2) (node X (hole 0) (hole 1))) as K.
  change (chkHt tableT4 (L2 J1 J2) (node X (hole 0) (hole 1))) with (chkH (L2 J1 J2) (node X (hole 0) (hole 1))) in K.
  pose proof (mkP_ok (chkH (L2 J1 J2) (node X (hole 0) (hole 1)))) as M.
  unfold gR2P, L2, node, thmP_of, sg, hole in *. run.
Qed.

Definition rule2PC : Combination := comp gateP gR2P.
Lemma rule2PC_ok : sg_ok rule2PC = true. Proof. vm_compute. reflexivity. Qed.
Lemma rule2PC_inv : forall X J1 c1 J2 c2 w, rule2PC @ (sg X '* (thmP_of J1 c1 '* thmP_of J2 c2)) ==> w ->
  isFk (rv X J1 J2) = true /\ w = thmP_of (rv X J1 J2) (node X c1 c2).
Proof.
  intros X J1 c1 J2 c2 w H. unfold rule2PC in H. apply comp_iff in H as [m [Hm H]].
  pose proof (eval_deterministic _ _ Hm _ (gR2P_eval X J1 c1 J2 c2)) as ->. exact (gateP_inv _ _ _ H).
Qed.

Definition gR0P : Combination := Eval cbv -[chkHF sg_read get_r get_l mkP thmP_nm sg_nm sgtab] in
  to_tree (star "a"
   ((star "X"
      ((star "c"
         ((star "R"
            (Ref "R" ''* (BigStep.updates.tagger_t (Val thmP_nm)
                 @@ (BigStep.updates.tagger_t (fk (Val sg_nm) (fk (Val mkP @@ Ref "R") (Ref "c"))) @@ Val 'K))))
          @@ (Val chkHF @@ fk (Val sg_read @@ (Val ('K1 sgtab) @@ Ref "c")) (fk (Val Lf) (Ref "c")))))
       @@ fk (sm (Val get_l @@ Ref "X")) (fk (Val get_r @@ Ref "X") (fk (Val Lf) (Val Lf)))))
    @@ (Val sg_read @@ Ref "a"))).

Lemma gR0P_eval : forall X, gR0P @ sg X ==> (chkS4 (node X Lf Lf) '* thmP_of (chkS4 (node X Lf Lf)) (node X Lf Lf)).
Proof.
  intros X.
  pose proof (sg_read_ok X) as D0.
  pose proof (get_l_spec X) as A0. pose proof (get_r_spec X) as B0.
  pose proof sgtab_read as T.
  pose proof (chkHF_ok tableT4 Lf (node X Lf Lf)) as K.
  change (chkHt tableT4 Lf (node X Lf Lf)) with (chkS4 (node X Lf Lf)) in K.
  pose proof (mkP_ok (chkS4 (node X Lf Lf))) as M.
  unfold gR0P, node, thmP_of in *. unfold sg at 1. run.
Qed.

Definition rule0PC : Combination := comp gateP gR0P.
Lemma rule0PC_ok : sg_ok rule0PC = true. Proof. vm_compute. reflexivity. Qed.
Lemma rule0PC_inv : forall X w, rule0PC @ sg X ==> w ->
  isFk (chkS4 (node X Lf Lf)) = true /\ w = thmP_of (chkS4 (node X Lf Lf)) (node X Lf Lf).
Proof.
  intros X w H. unfold rule0PC in H. apply comp_iff in H as [m [Hm H]].
  pose proof (eval_deterministic _ _ Hm _ (gR0P_eval X)) as ->. exact (gateP_inv _ _ _ H).
Qed.

Definition ruleE2P : Combination := Eval cbv -[equal get_r get_l get_s sg_nm] in
  to_tree (star "n" (star "a" (star "U"
    ((star "x" (Val equal @@ Ref "U" @@ (BigStep.updates.lab (fk (Val sg_nm) (Ref "x")) ''* Val (ThmP '* ThmP))
        @@ Val (Sm ThmP) @@ Val Lf))
     @@ XU1)))).
Definition ruleEV2P (U : Combination) : Combination :=
  if combination_eq_dec U (Sg (R3c (PU1 U)) '* (ThmP '* ThmP)) then Sm ThmP else Lf.
Lemma ruleE2P_ok : forall m a U, ruleE2P @ m @r a @r U ==> ruleEV2P U.
Proof.
  intros m a U. unfold ruleEV2P, PU1, R3c, Sg.
  set (P0 := match Lo U with Sm P => P | _ => Lf end).
  pose proof (get_l_spec U) as A1. pose proof (get_s_spec (Lo U)) as A2.
  assert (A2b : get_s @ Lo U ==> P0) by (unfold P0; destruct (Lo U); exact A2). clear A2.
  pose proof (get_r_spec P0) as A3. pose proof (get_r_spec (Ro P0)) as A4.
  pose proof (get_r_spec (Ro (Ro P0))) as A5. pose proof (get_r_spec (Ro (Ro (Ro P0)))) as A6.
  pose proof (get_r_spec (Ro (Ro (Ro (Ro P0))))) as A7.
  set (x := Ro (Ro (Ro (Ro (Ro P0))))) in *.
  pose proof (equal_bt U ('label[Fk sg_nm x] '* (ThmP '* ThmP))) as E1. sp2 E1.
  destruct (combination_eq_dec U _); cbn [bt] in *; unfold ruleE2P, XU1, R3 in *; run.
Qed.

Definition ruleE0P : Combination := Eval cbv -[equal get_r sg_nm] in
  to_tree (star "n" (star "a" (star "U"
    (Val equal @@ Ref "U" @@ BigStep.updates.lab (fk (Val sg_nm) (R3 (Ref "U"))) @@ Val (Sm ThmP) @@ Val Lf)))).
Definition ruleEV0P (U : Combination) : Combination := if combination_eq_dec U (Sg (R3c U)) then Sm ThmP else Lf.
Lemma ruleE0P_ok : forall m a U, ruleE0P @ m @r a @r U ==> ruleEV0P U.
Proof.
  intros m a U. unfold ruleEV0P, R3c, Sg.
  pose proof (get_r_spec U) as A1. pose proof (get_r_spec (Ro U)) as A2. pose proof (get_r_spec (Ro (Ro U))) as A3.
  pose proof (equal_bt U ('label[Fk sg_nm (Ro (Ro (Ro U)))])) as E1. sp2 E1.
  destruct (combination_eq_dec U _); cbn [bt] in *; unfold ruleE0P, R3 in *; run.
Qed.

Definition rule2P_nm : Combination := Nat.iter 139 Sm Lf.
Definition rule0P_nm : Combination := Nat.iter 140 Sm Lf.
Definition D_rule2P : Combination := guard1 (sty rule2PC) '* ruleE2P.
Definition D_rule0P : Combination := guard1 (sty rule0PC) '* ruleE0P.
Definition rule2P : Combination := 'tagged[rule2PC, rule2P_nm].
Definition rule0P : Combination := 'tagged[rule0PC, rule0P_nm].

Theorem rule2P_eval : forall X J1 c1 J2 c2, isFk (rv X J1 J2) = true ->
  rule2P @ (sg X '* (thmP_of J1 c1 '* thmP_of J2 c2)) ==> thmP_of (rv X J1 J2) (node X c1 c2).
Proof.
  intros X J1 c1 J2 c2 Hf. unfold rule2P. apply tagged_eval. unfold rule2PC. apply comp_iff.
  eexists; split; [apply gR2P_eval|].
  destruct (rv X J1 J2) as [| |a b]; [discriminate|discriminate|apply gateP_fork].
Qed.
Theorem rule0P_eval : forall X, isFk (chkS4 (node X Lf Lf)) = true ->
  rule0P @ sg X ==> thmP_of (chkS4 (node X Lf Lf)) (node X Lf Lf).
Proof.
  intros X Hf. unfold rule0P. apply tagged_eval. unfold rule0PC. apply comp_iff.
  eexists; split; [apply gR0P_eval|].
  destruct (chkS4 (node X Lf Lf)) as [| |a b]; [discriminate|discriminate|apply gateP_fork].
Qed.

(** ** conclP : ThmP -> Prop_, a projection *)
Definition conclPC : Combination := comp get_l (comp sg_read (comp get_r (comp get_s get_l))).
Lemma conclPC_ok : sg_ok conclPC = true. Proof. vm_compute. reflexivity. Qed.
Lemma conclPC_eval : forall J c, conclPC @ thmP_of J c ==> prop_of J.
Proof.
  intros J c. destruct (tagged_CV (Fk (prop_of J) c) thmP_nm) as (e1 & f1 & d1 & V1 & V2 & V3 & V4).
  pose proof (get_l_spec (Fk (prop_of J) c)) as A1. cbn [Lo] in A1.
  unfold conclPC, comp, thmP_of in *. run.
Qed.
Definition conclPE : Combination := Eval cbv -[equal] in
  to_tree (star "n" (star "a" (star "U" (Val equal @@ Ref "U" @@ Val ThmP @@ Val (Sm Prop_) @@ Val Lf)))).
Definition conclPEV (U : Combination) : Combination := if combination_eq_dec U ThmP then Sm Prop_ else Lf.
Lemma conclPE_ok : forall m a U, conclPE @ m @r a @r U ==> conclPEV U.
Proof.
  intros m a U. unfold conclPEV.
  pose proof (equal_bt U ThmP) as E1. sp2 E1.
  destruct (combination_eq_dec U _); cbn [bt] in *; unfold conclPE in *; run.
Qed.
Definition conclP_nm : Combination := Nat.iter 141 Sm Lf.
Definition D_conclP : Combination := guard1 (sty conclPC) '* conclPE.
Definition conclP : Combination := 'tagged[conclPC, conclP_nm].
Theorem conclP_eval : forall J c, conclP @ thmP_of J c ==> prop_of J.
Proof. intros. unfold conclP. apply tagged_eval, conclPC_eval. Qed.

(** ** Soundness and typing at any O declaring ThmP, Sg, Prop *)
Section PSound.
Variable O : Combination.
Hypothesis HT : declares_ThmP O.
Hypothesis HS : declares_Sg O.
Hypothesis HP : declares_Prop O.

Theorem rule2P_decl_sound : decl_sound O rule2P_nm D_rule2P.
Proof.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned O HS _ _ _ _ HC rule2PC_ok Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (ruleE2P_ok _ _ U)) as EU.
  unfold ruleEV2P in EU. destruct (combination_eq_dec U _) as [EU'|]; [|discriminate]. injection EU as EV. subst V.
  rewrite EU' in Hv. clear EU'.
  destruct (pair_type_inv O v _ _ Hv) as [x [v12 [-> [Hx H12]]]].
  apply (sg_value O HS) in Hx. subst x.
  destruct (pair_type_inv O v12 _ _ H12) as [v1 [v2 [-> [Hv1 Hv2]]]].
  destruct (ThmP_holds_O O HT HS HP v1 Hv1) as [J1 [c1 [-> [_ [H1 _]]]]].
  destruct (ThmP_holds_O O HT HS HP v2 Hv2) as [J2 [c2 [-> [_ [H2 _]]]]].
  apply evaln_eval in Hw. destruct (rule2PC_inv _ _ _ _ _ _ Hw) as [Hf ->].
  assert (E : chkS4 (node (R3c (PU1 U)) c1 c2) = rv (R3c (PU1 U)) J1 J2) by (rewrite chkS4_node, H1, H2; reflexivity).
  apply (ThmP_intro_O O HT HS); [exact E|].
  destruct (chkR4_sound _ _ (chkS4_chkR4 (node (R3c (PU1 U)) c1 c2))) as [E0|[_ V]];
    [rewrite E in E0; rewrite E0 in Hf; discriminate Hf|rewrite <- E; exact V].
Qed.

Theorem rule0P_decl_sound : decl_sound O rule0P_nm D_rule0P.
Proof.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned O HS _ _ _ _ HC rule0PC_ok Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (ruleE0P_ok _ _ U)) as EU.
  unfold ruleEV0P in EU. destruct (combination_eq_dec U _) as [EU'|]; [|discriminate]. injection EU as EV. subst V.
  rewrite EU' in Hv. apply (sg_value O HS) in Hv. subst v.
  apply evaln_eval in Hw. destruct (rule0PC_inv _ _ Hw) as [Hf ->].
  apply (ThmP_intro_O O HT HS); [reflexivity|].
  destruct (chkR4_sound _ _ (chkS4_chkR4 (node (R3c U) Lf Lf))) as [E0|[_ V]];
    [rewrite E0 in Hf; discriminate Hf|exact V].
Qed.

Theorem conclP_decl_sound : decl_sound O conclP_nm D_conclP.
Proof.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned O HS _ _ _ _ HC conclPC_ok Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (conclPE_ok _ _ U)) as EU.
  unfold conclPEV in EU. destruct (combination_eq_dec U _) as [->|]; [|discriminate]. injection EU as EV. subst V.
  destruct (ThmP_holds_O O HT HS HP v Hv) as [J [c' [-> [TP _]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (conclPC_eval J c')) as ->. exact TP.
Qed.

Hypothesis H2 : O @ rule2P_nm @r tp O ==> Sm D_rule2P.
Hypothesis H0 : O @ rule0P_nm @r tp O ==> Sm D_rule0P.
Hypothesis HC : O @ conclP_nm @r tp O ==> Sm D_conclP.

Theorem rule2P_typed : infer O @ rule2P ==> Sm ('label[rule2P_nm]).
Proof. exact (genRF_typed O HS rule2PC ruleE2P rule2P_nm rule2PC_ok H2). Qed.
Theorem rule0P_typed : infer O @ rule0P ==> Sm ('label[rule0P_nm]).
Proof. exact (genRF_typed O HS rule0PC ruleE0P rule0P_nm rule0PC_ok H0). Qed.
Theorem conclP_typed : infer O @ conclP ==> Sm ('label[conclP_nm]).
Proof. exact (genRF_typed O HS conclPC conclPE conclP_nm conclPC_ok HC). Qed.

Theorem rule2P_type : forall X, tp O @ 'label[rule2P_nm] @r (Sg X '* (ThmP '* ThmP)) ==> Sm ThmP.
Proof.
  intros X. eapply tp_abs; [exact H2|]. apply elim_of_fwd.
  pose proof (ruleE2P_ok rule2P_nm (tp O) (Sg X '* (ThmP '* ThmP))) as E. unfold ruleEV2P in E.
  destruct (combination_eq_dec _ _) as [_|n]; [exact E|contradiction n; reflexivity].
Qed.
Theorem rule0P_type : forall X, tp O @ 'label[rule0P_nm] @r Sg X ==> Sm ThmP.
Proof.
  intros X. eapply tp_abs; [exact H0|]. apply elim_of_fwd.
  pose proof (ruleE0P_ok rule0P_nm (tp O) (Sg X)) as E. unfold ruleEV0P in E.
  destruct (combination_eq_dec _ _) as [_|n]; [exact E|contradiction n; reflexivity].
Qed.
Theorem conclP_type : tp O @ 'label[conclP_nm] @r ThmP ==> Sm Prop_.
Proof.
  eapply tp_abs; [exact HC|]. apply elim_of_fwd.
  pose proof (conclPE_ok conclP_nm (tp O) ThmP) as E. unfold conclPEV in E.
  destruct (combination_eq_dec _ _) as [_|n]; [exact E|contradiction n; reflexivity].
Qed.
Theorem conclP_app_typed : forall e, infer_expression O @ e ==> Sm ThmP ->
  infer_expression O @ Fk (Sm conclP) e ==> Sm Prop_.
Proof. intros e H. eapply ie_fork; [apply ie_stem, conclP_typed|exact H|exact conclP_type]. Qed.

(** ** Replay, as r135 *)
Definition app2P (X e1 e2 : Combination) : Combination := Fk (Sm rule2P) (pairE (Sm (sg X)) (pairE e1 e2)).
Definition app0P (X : Combination) : Combination := Fk (Sm rule0P) (Sm (sg X)).
Definition goodP (c e : Combination) : Prop :=
  exists c', e ==> thmP_of (chkS4 c) c' /\ chkS4 c' = chkS4 c /\ infer_expression O @ e ==> Sm ThmP.

Lemma app2P_good : forall t P c e1 e2 A B, goodP A e1 -> goodP B e2 ->
  rv (Fk t P) (chkS4 A) (chkS4 B) = chkS4 c -> isFk (chkS4 c) = true -> goodP c (app2P (Fk t P) e1 e2).
Proof.
  intros t P c e1 e2 A B [a1 [E1 [K1 T1]]] [a2 [E2 [K2 T2]]] Hr Hf.
  exists (node (Fk t P) a1 a2). split; [|split].
  - eapply eval_pair; [apply eval_val|apply pairE_eval; [apply eval_val|apply pairE_eval; [exact E1|exact E2]]|].
    rewrite <- Hr. apply rule2P_eval. rewrite Hr. exact Hf.
  - rewrite chkS4_node, K1, K2. exact Hr.
  - eapply ie_fork; [apply ie_stem, rule2P_typed| |apply rule2P_type].
    apply pairE_typed; [apply ie_stem, sg_typed_one, HS|apply pairE_typed; assumption].
Qed.
Lemma app0P_good : forall X, isFk (chkS4 (node X Lf Lf)) = true -> goodP (node X Lf Lf) (app0P X).
Proof.
  intros X Hf. exists (node X Lf Lf). split; [|split; [reflexivity|]].
  - apply eval_arg_value with (v2 := sg X); [apply eval_val|]. apply rule0P_eval, Hf.
  - eapply ie_fork; [apply ie_stem, rule0P_typed|apply ie_stem, sg_typed_one, HS|apply rule0P_type].
Qed.
End PSound.

Definition dummyP : Combination := app0P dX.
Fixpoint replayP (lem : Combination -> option Combination) (c : Combination) : Combination :=
  match lem c with Some e => e | None =>
  match c with
  | Fk (Sm t) (Fk P (Fk c1 c2)) =>
      match isFk (chkS4 c1), isFk (chkS4 c2) with
      | true, true => app2P (Fk t P) (replayP lem c1) (replayP lem c2)
      | true, false => app2P (Fk t P) (replayP lem c1) dummyP
      | false, true => app2P (Fk t P) dummyP (replayP lem c2)
      | false, false => app0P (Fk t P)
      end
  | _ => Lf
  end end.

Section ReplayP.
Variable O : Combination.
Hypothesis HT : declares_ThmP O.
Hypothesis HS : declares_Sg O.
Hypothesis HP : declares_Prop O.
Hypothesis H2 : O @ rule2P_nm @r tp O ==> Sm D_rule2P.
Hypothesis H0 : O @ rule0P_nm @r tp O ==> Sm D_rule0P.

Local Ltac bad H := unfold chkS4, chkH in H; cbn [chkHt] in H; discriminate H.
Theorem replayP_ok : forall lem, (forall c e, lem c = Some e -> isFk (chkS4 c) = true -> goodP O c e) ->
  forall c, isFk (chkS4 c) = true -> goodP O c (replayP lem c).
Proof.
  intros lem HL.
  assert (DG : goodP O (node dX Lf Lf) dummyP) by (apply (app0P_good O HS H0); vm_compute; reflexivity).
  fix IH 1. intros c Hf.
  destruct (lem c) as [e|] eqn:EL.
  { replace (replayP lem c) with e by (destruct c; cbn [replayP]; rewrite EL; reflexivity). exact (HL c e EL Hf). }
  destruct c as [|u|h d]; [bad Hf|bad Hf|].
  destruct h as [|t|hx hy];
    [unfold chkS4, chkH in Hf; cbn [chkHt] in Hf; rewrite nthP_Lf in Hf; discriminate Hf| |bad Hf].
  destruct d as [|u|P cs]; [bad Hf|bad Hf|].
  destruct cs as [|u|c1 c2]; [bad Hf|bad Hf|].
  cbn [replayP]. rewrite EL.
  pose proof (chkS4_node (Fk t P) c1 c2) as Ec. unfold node in Ec. cbn [Lo Ro] in Ec. rewrite Ec in Hf.
  destruct (chkS4_dich c1) as [L1|F1]; destruct (chkS4_dich c2) as [L2|F2].
  - rewrite L1, L2 in *. cbn [isFk].
    assert (E0 : chkS4 (Fk (Sm t) (Fk P (Fk c1 c2))) = chkS4 (node (Fk t P) Lf Lf))
      by (rewrite Ec, chkS4_node; reflexivity).
    unfold goodP. rewrite E0. apply (app0P_good O HS H0). rewrite <- E0, Ec. exact Hf.
  - rewrite L1, F2 in *. cbn [isFk].
    apply (app2P_good O HS H2 t P _ _ _ _ c2 DG (IH c2 F2)); [|rewrite Ec; exact Hf].
    rewrite Ec. apply rv_anyL. exact Hf.
  - rewrite F1, L2 in *. cbn [isFk].
    apply (app2P_good O HS H2 t P _ _ _ c1 _ (IH c1 F1) DG); [|rewrite Ec; exact Hf].
    rewrite Ec. apply rv_anyR. exact Hf.
  - rewrite F1, F2. apply (app2P_good O HS H2 t P _ _ _ c1 c2 (IH c1 F1) (IH c2 F2)); [|rewrite Ec; exact Hf].
    rewrite Ec. reflexivity.
Qed.
End ReplayP.

(** ** The ontology O_R7: Sg, ThmP, rule2P, rule0P, Prop, conclP *)
Definition rows_R7 : list (Combination * Combination) :=
  [(thmP_nm, D_ThmP); (rule2P_nm, D_rule2P); (rule0P_nm, D_rule0P); (prop_nm, D_Prop); (conclP_nm, D_conclP)].
Definition O_R7 : Combination := alt sg_entry (rows rows_R7).

Lemma rows_R7_partial : forall n, exists p, rows rows_R7 @ n ==> p.
Proof. intros n. destruct (appl_inv _ _ _ _ (rows_spec rows_R7 n Lf)) as [p [Hp _]]. eexists; exact Hp. Qed.

Lemma O_R7_inv : forall n a D, O_R7 @ n @r a ==> Sm D ->
  (exists x, n = Fk sg_nm x /\ D = D_Sg) \/ lookup rows_R7 n = Some D.
Proof.
  intros n a D H. unfold O_R7 in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - injection E as <-. left. exact (sg_entry_inv _ _ _ H1).
  - right. pose proof (eval_deterministic _ _ H2 _ (rows_spec _ n _)) as E.
    destruct (lookup rows_R7 n); cbn [opt] in E; [injection E as ->; reflexivity|discriminate].
Qed.

Local Ltac row7 n := unfold O_R7; apply alt_none; [apply sg_entry_miss; reflexivity|exact (rows_spec rows_R7 n (tp O_R7))].
Lemma O_R7_rowT : declares_ThmP O_R7. Proof. unfold declares_ThmP. row7 thmP_nm. Qed.
Lemma O_R7_row2 : O_R7 @ rule2P_nm @r tp O_R7 ==> Sm D_rule2P. Proof. row7 rule2P_nm. Qed.
Lemma O_R7_row0 : O_R7 @ rule0P_nm @r tp O_R7 ==> Sm D_rule0P. Proof. row7 rule0P_nm. Qed.
Lemma O_R7_rowP : declares_Prop O_R7. Proof. unfold declares_Prop. row7 prop_nm. Qed.
Lemma O_R7_rowC : O_R7 @ conclP_nm @r tp O_R7 ==> Sm D_conclP. Proof. row7 conclP_nm. Qed.

Lemma O_R7_Sg : declares_Sg O_R7.
Proof.
  intros x D. split.
  - intros H. destruct (O_R7_inv _ _ _ H) as [[x' [_ ->]]|E]; [reflexivity|discriminate E].
  - intros ->. unfold O_R7. apply alt_some; [apply sg_entry_hit|apply rows_R7_partial].
Qed.

Theorem O_R7_declares : declares_ThmP O_R7 /\ declares_Sg O_R7 /\ declares_Prop O_R7.
Proof. exact (conj O_R7_rowT (conj O_R7_Sg O_R7_rowP)). Qed.

Theorem O_R7_sound : ontology_sound O_R7.
Proof.
  destruct O_R7_declares as [HT [HS HP]].
  intros n D H. destruct (O_R7_inv _ _ _ H) as [[x [-> ->]]|HL]; [apply sg_decl_sound|].
  apply r89.lookup_In in HL. unfold rows_R7 in HL. cbn [In] in HL.
  destruct HL as [HL|[HL|[HL|[HL|[HL|[]]]]]]; injection HL as <- <-;
    [apply thmP_decl_sound|exact (rule2P_decl_sound O_R7 HT HS HP)|exact (rule0P_decl_sound O_R7 HT HS)
    |apply prop_decl_sound|exact (conclP_decl_sound O_R7 HT HS HP)].
Qed.

(** ** Examples: x = x + 0 and m + n = n + m built by replay; conclP projects the stored Prop *)
Definition x0P : Combination := replayP (fun _ => None) r102.cert_x0'.
Theorem x0P_built : infer_expression O_R7 @ x0P ==> Sm ThmP /\
  exists c', x0P ==> thmP_of (EqJ sN 'I r102.plus0N) c'.
Proof.
  destruct O_R7_declares as [HT [HS HP]].
  destruct (replayP_ok O_R7 HS O_R7_row2 O_R7_row0 (fun _ => None) ltac:(discriminate) r102.cert_x0')
    as [c' [E [_ T]]]; [rewrite cert_x0_check4; reflexivity|].
  rewrite cert_x0_check4 in E. split; [exact T|exists c'; exact E].
Qed.
Theorem conclP_x0 : infer_expression O_R7 @ Fk (Sm conclP) x0P ==> Sm Prop_ /\
  Fk (Sm conclP) x0P ==> prop_of (EqJ sN 'I r102.plus0N).
Proof.
  destruct O_R7_declares as [HT [HS HP]]. destruct x0P_built as [T [c' E]].
  split; [exact (conclP_app_typed O_R7 HS O_R7_rowC _ T)|].
  eapply eval_pair; [apply eval_val|exact E|apply conclP_eval].
Qed.

Definition thmP_lemA : Combination := thmP_of J_lemA r132.cert_lemA.
Definition thmP_lemB : Combination := thmP_of J_lemB r132.cert_lemB.
Definition lemABP (c : Combination) : option Combination :=
  if ceq c r132.cert_lemA then Some (Sm thmP_lemA) else
  if ceq c r132.cert_lemB then Some (Sm thmP_lemB) else None.
Definition commP : Combination := replayP lemABP r132.cert_comm.
Theorem commP_built : infer_expression O_R7 @ commP ==> Sm ThmP /\ exists c', commP ==> thmP_of J_comm c'.
Proof.
  destruct O_R7_declares as [HT [HS HP]].
  assert (HL : forall c e, lemABP c = Some e -> isFk (chkS4 c) = true -> goodP O_R7 c e).
  { intros c e E _. unfold lemABP in E.
    destruct (ceq c r132.cert_lemA) eqn:EA; [apply ceq_iff in EA; subst c; injection E as <-|].
    - exists r132.cert_lemA. rewrite r132.lemA_check.
      split; [apply eval_val|split; [reflexivity|apply ie_stem]].
      apply (ThmP_intro_O O_R7 HT HS); [exact r132.lemA_check|reflexivity].
    - destruct (ceq c r132.cert_lemB) eqn:EB; [apply ceq_iff in EB; subst c; injection E as <-|discriminate E].
      exists r132.cert_lemB. rewrite r132.lemB_check.
      split; [apply eval_val|split; [reflexivity|apply ie_stem]].
      apply (ThmP_intro_O O_R7 HT HS); [exact r132.lemB_check|reflexivity]. }
  pose proof r132.plus_comm_check as C.
  destruct (replayP_ok O_R7 HS O_R7_row2 O_R7_row0 lemABP HL r132.cert_comm) as [c' [E [_ T]]];
    [rewrite C; reflexivity|].
  rewrite C in E. split; [exact T|exists c'; exact E].
Qed.
Theorem conclP_comm : infer_expression O_R7 @ Fk (Sm conclP) commP ==> Sm Prop_ /\
  Fk (Sm conclP) commP ==> prop_of J_comm.
Proof.
  destruct O_R7_declares as [HT [HS HP]]. destruct commP_built as [T [c' E]].
  split; [exact (conclP_app_typed O_R7 HS O_R7_rowC _ T)|].
  eapply eval_pair; [apply eval_val|exact E|apply conclP_eval].
Qed.

(** A forged theorem: x = x + 0 paired with the empty certificate *)
Theorem forged_x0_untyped : ~ infer O_R7 @ thmP_of (EqJ sN 'I r102.plus0N) Lf ==> Sm ThmP.
Proof.
  destruct O_R7_declares as [HT [HS HP]]. apply (forged_ThmP_has_no_type O_R7 HT HS HP).
  intro E. unfold chkS4, chkH in E. cbn [chkHt] in E. discriminate E.
Qed.

From Stdlib Require Import NArith.
Eval vm_compute in (r99.nsize thmP_guard, r99.nsize coreP, r99.nsize rule2PC, r99.nsize rule0PC,
  r99.nsize conclPC, r99.nsize ruleE2P, r99.nsize ruleE0P, r99.nsize conclPE).
Eval vm_compute in (r99.nsize thmJg_prog, r99.nsize rule2C, r99.nsize rule0C, r99.nsize conclC,
  r99.nsize ruleE2, r99.nsize conclE, r99.nsize prop_guard).

Definition r137_results := (thmP_guard_hit, thmP_guard_inv, thmP_decl_sound, ThmP_holds_O, ThmP_intro_O,
  forged_ThmP_has_no_type, (rule2P_eval, rule0P_eval, conclP_eval),
  (rule2P_decl_sound, rule0P_decl_sound, conclP_decl_sound, rule2P_type, rule0P_type, conclP_type),
  (replayP_ok, O_R7_declares, O_R7_sound),
  (x0P_built, conclP_x0, commP_built, conclP_comm, forged_x0_untyped)).
Print Assumptions r137_results.
