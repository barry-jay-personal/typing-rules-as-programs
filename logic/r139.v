(** * r139 (2026-12-07): "A proposition is a type P which, as a value, is represented by code[P]."
      P = Pf[J] (r120), the abstract proof type whose name pairs pf_nm with the bare judgement J.
      PropC = label[propC_nm],  propC_nm = Sm^144 Lf,  a proposition value: propC_of J = tagged[code (Pf J), propC_nm].
    The carrier code (Pf J) is concrete (code_concrete), so it is its own type; the guard admits
    a carrier type F when F = code (Pf J) for the J read from F (decode, label, pf parameter) and
    validJ J.  No concreteness of J is needed: decode inverts code on both of its label clauses.
      ThmC = label[thmC_nm],  a theorem: thmC_of J c = tagged[sg (Fk (code (Pf J)) c), thmC_nm].
    The carrier is the singleton of the raw pair (code, certificate), as in r137 (a pair carrier
    would have type code (Pf J) '* Sg c, which keeps J too, but the guard sees only the pair type;
    we keep r137's shape so that rules and replay carry over unchanged).
    The guard admits Sg (Fk P c) when P = code (Pf J) for J read from P, chkS4 c = J and validJ J.
    rule2C/rule0C read J_i from the stored codes (no recheck); conclC : ThmC -> PropC re-tags the
    stored code. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions updates booleans department divergence.
From BigStep Require lists identifiers.
From Meta Require m19.
From Reflect Require Import r28 r42 r43 r45 r46 r47 r64 r65 r66.
From Reflect Require Import r1 r92 r97 r98 r99 r101 r103 r104 r108 r109 r110 r111 r119 r120 r121 r122 r125 r133 r134 r135 r136 r137.
From Reflect Require r89 r91 r102 r124.
Open Scope string_scope.

Local Notation Lo := BigStep.functions.left_of.
Local Notation Ro := BigStep.functions.right_of.
Local Notation get_s := BigStep.updates.get_s.
Local Notation code := BigStep.identifiers.code.
Local Notation decode := BigStep.identifiers.decode.
Local Notation code_p := BigStep.identifiers.code_p.
Local Notation decode_p := BigStep.identifiers.decode_p.
Local Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].
Local Ltac detx := repeat match goal with
  H1 : ?e ==> ?x, H2 : ?e ==> ?y |- _ =>
    tryif constr_eq x y then fail else
    (pose proof (eval_deterministic _ _ H1 _ H2) as ?E; clear H2;
     first [discriminate E | injection E as ?E; subst | subst])
  end.
Local Ltac sp2 H := destruct (appl_inv _ _ _ _ H) as (? & ? & ?); clear H.

Local Opaque equal chkSF4 chkHF get_par get_l get_r get_s extQ4_1 subF sg_read get_label get_tagged cdither validJQ
  BigStep.identifiers.code_p BigStep.identifiers.decode_p.

(** ** Reading J from a code, and building code (Pf J) *)
Definition Jc (P : Combination) : Combination :=
  match decode P with
  | Some A => match label_of A with
              | Some n => match par_of pf_nm n with Some J => J | None => Lf end
              | None => Lf end
  | None => Lf end.
Lemma Jc_code : forall J, Jc (code (Pf J)) = J.
Proof.
  intros J. unfold Jc. rewrite BigStep.identifiers.decode_code. unfold Pf. rewrite label_of_label.
  cbn [par_of]. destruct (combination_eq_dec pf_nm pf_nm) as [_|n]; [reflexivity|contradiction n; reflexivity].
Qed.

Definition jC : Combination := Eval cbv -[decode_p get_label get_par pf_nm] in to_tree (star "P"
  (''onStem1 (star "A" (''onStem1 (star "n" (''onStem1 (star "J" (Ref "J")) @@ (Val (get_par pf_nm) @@ Ref "n")))
      @@ (Val get_label @@ Ref "A")))
   @@ (Val decode_p @@ Ref "P"))).
Lemma jC_ok : forall P, jC @ P ==> Jc P.
Proof.
  intros P. unfold Jc. pose proof (BigStep.identifiers.decode_p_eval P) as K1.
  destruct (decode P) as [A|]; cbn [opt] in K1; [|unfold jC; run].
  pose proof (get_label_spec A) as K2.
  destruct (label_of A) as [n|]; cbn [opt] in K2; [|unfold jC; run].
  pose proof (get_par_spec pf_nm n) as K3.
  destruct (par_of pf_nm n) as [J|]; cbn [opt] in K3; unfold jC; run.
Qed.

Definition mkPf : Combination := Eval cbv -[pf_nm] in to_tree (star "J"
  (fk (Val (Sm (Sm Lf))) (fk (Val Lf) (fk (Val pf_nm) (Ref "J"))))).
Lemma mkPf_ok : forall J, mkPf @ J ==> Pf J.
Proof. intros J. unfold mkPf, Pf. run. Qed.
Definition mkC : Combination := comp code_p mkPf.
Lemma mkC_ok : forall J, mkC @ J ==> code (Pf J).
Proof. intros J. unfold mkC. apply comp_iff. eexists; split; [apply mkPf_ok|apply BigStep.identifiers.code_p_eval]. Qed.

Local Opaque jC mkC.

(** ** PropC: the guard reads J from the carrier type F and admits F = code (Pf J) with validJ J *)
Definition propC_nm : Combination := Nat.iter 144 Sm Lf.
Definition PropC : Combination := 'label[propC_nm].
Definition propC_of (J : Combination) : Combination := 'tagged[code (Pf J), propC_nm].

Definition propC_guard : Combination :=
  'S2['S2['K1 andT, 'S2['S2['K1 equal, 'I], comp mkC jC]], comp validJQ jC].
Definition propCV (F : Combination) : bool :=
  (if combination_eq_dec F (code (Pf (Jc F))) then true else false) && validJ (Jc F).
Lemma propC_guard_ok : forall F, propC_guard @ F ==> bt (propCV F).
Proof.
  intros F. unfold propCV. set (J := Jc F).
  assert (HM : comp mkC jC @ F ==> code (Pf J)) by (apply comp_iff; eexists; split; [apply jC_ok|apply mkC_ok]).
  assert (HV : comp validJQ jC @ F ==> bt (validJ J)) by (apply comp_iff; eexists; split; [apply jC_ok|apply validJQ_ok]).
  pose proof (equal_bt F (code (Pf J))) as E1. sp2 E1.
  pose proof (andT_ok (if combination_eq_dec F (code (Pf J)) then true else false) (validJ J)) as A1. sp2 A1.
  unfold propC_guard. run.
Qed.
Lemma propCV_true : forall F, propCV F = true -> exists J, F = code (Pf J) /\ validJ J = true.
Proof.
  intros F H. unfold propCV in H. destruct (combination_eq_dec F _) as [E|]; [|discriminate H].
  exists (Jc F). split; [exact E|exact H].
Qed.
Lemma propCV_code : forall J, validJ J = true -> propCV (code (Pf J)) = true.
Proof.
  intros J V. unfold propCV. rewrite Jc_code, V.
  destruct (combination_eq_dec _ _) as [_|n]; [reflexivity|contradiction n; reflexivity].
Qed.

Definition D_PropC : Combination := propC_guard '* thm_elim.

Lemma guard_D_PropC : forall F, guard_of @ D_PropC @r F ==> 'K -> exists J, F = code (Pf J) /\ validJ J = true.
Proof.
  intros F H. destruct (BigStep.typing.app2_inv _ _ _ _ H) as [g [Hg H']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  pose proof (eval_deterministic _ _ H' _ (propC_guard_ok F)) as E.
  apply propCV_true. destruct (propCV F); [reflexivity|discriminate E].
Qed.

Theorem propC_decl_sound : forall O, decl_sound O propC_nm D_PropC.
Proof.
  intros O. apply decl_sound_by_typing_values. intros C U V _ HE.
  exfalso. exact (thm_elim_refuses _ _ _ _ _ HE).
Qed.

Definition declares_PropC (O : Combination) : Prop := O @ propC_nm @r tp O ==> Sm D_PropC.

Section PropCO.
Variable O : Combination.
Hypothesis HP : declares_PropC O.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

(** Every proposition value is the code of a proof type Pf J with J valid. *)
Theorem PropC_holds_O : forall v, v : PropC -> exists J, v = propC_of J /\ validJ J = true.
Proof.
  intros v H. destruct (no_junk O v _ H) as [x [F [D [-> [Hx [HD HG]]]]]].
  pose proof (eval_deterministic _ _ HD _ HP) as E. injection E as ->.
  destruct (guard_D_PropC _ HG) as [J [-> V]].
  pose proof (concrete_type_forces O _ x (BigStep.identifiers.code_concrete (Pf J)) Hx) as ->.
  exists J. split; [reflexivity|exact V].
Qed.

Theorem PropC_intro_O : forall J, validJ J = true -> propC_of J : PropC.
Proof.
  intros J V. apply (infer_tag O (code (Pf J)) propC_nm (code (Pf J)) D_PropC).
  - apply BigStep.identifiers.code_self_typed.
  - exact HP.
  - eapply BigStep.typing.app2; [apply guard_of_pair|].
    pose proof (propC_guard_ok (code (Pf J))) as G. rewrite (propCV_code J V) in G. exact G.
Qed.

Theorem invalid_propC_has_no_type : forall J, validJ J = false -> ~ propC_of J : PropC.
Proof.
  intros J V H. destruct (PropC_holds_O _ H) as [J' [E V']].
  apply (f_equal (fun t => match t with Fk (Sm (Fk Lf f)) _ => f | _ => Lf end)) in E.
  change (code (Pf J) = code (Pf J')) in E. apply BigStep.identifiers.code_inj in E.
  unfold Pf in E. injection E as ->. rewrite V in V'. discriminate.
Qed.
End PropCO.

(** ** ThmC: a theorem holds the code of its proof type and a certificate *)
Definition thmC_nm : Combination := Nat.iter 145 Sm Lf.
Definition ThmC : Combination := 'label[thmC_nm].
Definition thmC_of (J c : Combination) : Combination := 'tagged[sg (Fk (code (Pf J)) c), thmC_nm].

(** the check on a raw pair X = Fk P c: P = code (Pf (Jc P)), chkS4 c = Jc P, validJ (Jc P) *)
Definition jXC : Combination := comp jC get_l.
Definition coreC : Combination :=
  'S2['S2['K1 andT, 'S2['S2['K1 equal, get_l], comp mkC jXC]],
      'S2['S2['K1 andT, 'S2['S2['K1 equal, comp chkSF4 get_r], jXC]], comp validJQ jXC]].
Definition coreCV (X : Combination) : bool :=
  (if combination_eq_dec (Lo X) (code (Pf (Jc (Lo X)))) then true else false) &&
  ((if combination_eq_dec (chkS4 (Ro X)) (Jc (Lo X)) then true else false) && validJ (Jc (Lo X))).

Lemma coreC_ok : forall X, coreC @ X ==> bt (coreCV X).
Proof.
  intros X. unfold coreCV. set (J := Jc (Lo X)).
  assert (HJ : jXC @ X ==> J) by (unfold jXC; apply comp_iff; eexists; split; [apply get_l_spec|apply jC_ok]).
  assert (HP : comp mkC jXC @ X ==> code (Pf J)) by (apply comp_iff; eexists; split; [exact HJ|apply mkC_ok]).
  assert (HC : comp chkSF4 get_r @ X ==> chkS4 (Ro X))
    by (apply comp_iff; eexists; split; [apply get_r_spec|apply chkSF4_ok]).
  assert (HV : comp validJQ jXC @ X ==> bt (validJ J)) by (apply comp_iff; eexists; split; [exact HJ|apply validJQ_ok]).
  pose proof (get_l_spec X) as HL.
  pose proof (equal_bt (Lo X) (code (Pf J))) as E1. sp2 E1.
  pose proof (equal_bt (chkS4 (Ro X)) J) as E2. sp2 E2.
  pose proof (andT_ok (if combination_eq_dec (chkS4 (Ro X)) J then true else false) (validJ J)) as A2. sp2 A2.
  pose proof (andT_ok (if combination_eq_dec (Lo X) (code (Pf J)) then true else false)
     ((if combination_eq_dec (chkS4 (Ro X)) J then true else false) && validJ J)) as A1. sp2 A1.
  unfold coreC. run.
Qed.

Lemma coreCV_true : forall P c, coreCV (Fk P c) = true -> exists J, P = code (Pf J) /\ chkS4 c = J /\ validJ J = true.
Proof.
  intros P c H. unfold coreCV in H. cbn [Lo Ro] in H.
  destruct (combination_eq_dec P _) as [E1|]; [|discriminate H].
  destruct (combination_eq_dec (chkS4 c) _) as [E2|]; [|discriminate H].
  cbn [andb] in H. exists (Jc P). split; [exact E1|split; [exact E2|exact H]].
Qed.
Lemma coreCV_code : forall J c, chkS4 c = J -> validJ J = true -> coreCV (Fk (code (Pf J)) c) = true.
Proof.
  intros J c HJ V. unfold coreCV. cbn [Lo Ro]. rewrite Jc_code, HJ, V.
  destruct (combination_eq_dec _ _) as [_|n]; [|contradiction n; reflexivity].
  destruct (combination_eq_dec _ _) as [_|n]; [reflexivity|contradiction n; reflexivity].
Qed.

Local Opaque coreC.
Definition thmC_guard : Combination := Eval cbv -[coreC get_label get_par sg_nm] in to_tree (star "F"
  (''onStem1 (star "m" (''onStem1 (Val coreC) @@ (Val (get_par sg_nm) @@ Ref "m")))
   @@ (Val get_label @@ Ref "F"))).
Definition D_ThmC : Combination := thmC_guard '* thm_elim.

Lemma thmC_guard_hit : forall J c, chkS4 c = J -> validJ J = true -> thmC_guard @ Sg (Fk (code (Pf J)) c) ==> 'K.
Proof.
  intros J c HJ V.
  pose proof (get_label_spec (Sg (Fk (code (Pf J)) c))) as K1; cbn [label_of opt Sg] in K1.
  pose proof (get_par_spec sg_nm (Fk sg_nm (Fk (code (Pf J)) c))) as K2; cbn [par_of] in K2.
  destruct (combination_eq_dec sg_nm sg_nm) as [_|C]; [|contradiction]; cbn [opt] in K2.
  pose proof (coreC_ok (Fk (code (Pf J)) c)) as K3. rewrite (coreCV_code J c HJ V) in K3. cbn [bt] in K3.
  unfold thmC_guard, Sg; run.
Qed.

Local Ltac refute H := unfold thmC_guard in H; repeat (crunch; detx).
Lemma thmC_guard_inv : forall F, thmC_guard @ F ==> 'K ->
  exists J c, F = Sg (Fk (code (Pf J)) c) /\ chkS4 c = J /\ validJ J = true.
Proof.
  intros F H.
  pose proof (get_label_spec F) as K1.
  destruct (label_of F) as [m|] eqn:EL; cbn [opt] in K1; [|refute H].
  apply label_of_some in EL. subst F.
  pose proof (get_par_spec sg_nm m) as K2.
  destruct (par_of sg_nm m) as [X|] eqn:EP; cbn [opt] in K2; [|refute H].
  apply par_of_some in EP. subst m.
  pose proof (coreC_ok X) as K3. destruct (coreCV X) eqn:CV; cbn [bt] in K3; [|refute H].
  destruct X as [|u|p c]; [discriminate CV|discriminate CV|].
  destruct (coreCV_true p c CV) as [J [-> [HJ V]]]. exists J, c. split; [reflexivity|split; assumption].
Qed.

Theorem thmC_decl_sound : forall O, decl_sound O thmC_nm D_ThmC.
Proof.
  intros O. apply decl_sound_by_typing_values. intros C U V _ HE.
  exfalso. exact (thm_elim_refuses _ _ _ _ _ HE).
Qed.

Definition declares_ThmC (O : Combination) : Prop := O @ thmC_nm @r tp O ==> Sm D_ThmC.

Section ThmCO.
Variable O : Combination.
Hypothesis HT : declares_ThmC O.
Hypothesis HS : declares_Sg O.
Hypothesis HP : declares_PropC O.
Local Notation "t ':' T" := (infer O @ t ==> Sm T) (at level 70).

(** Every theorem holds the code of Pf J (whose tagging is a PropC value) and a certificate of J; J holds. *)
Theorem ThmC_holds_O : forall v, v : ThmC ->
  exists J c, v = thmC_of J c /\ propC_of J : PropC /\ chkS4 c = J /\ holdsJ J /\ validJ J = true.
Proof.
  intros v H. destruct (no_junk O v _ H) as [x [F [D [-> [Hx [HD HG]]]]]].
  pose proof (eval_deterministic _ _ HD _ HT) as E. injection E as ->.
  destruct (BigStep.typing.app2_inv _ _ _ _ HG) as [g [Hg HG']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  destruct (thmC_guard_inv _ HG') as [J [c [-> [HJ V]]]].
  pose proof (sg_value O HS x _ Hx) as ->.
  exists J, c. split; [reflexivity|]. split; [exact (PropC_intro_O O HP J V)|]. split; [exact HJ|].
  split; [|exact V].
  destruct (chkR4_sound _ _ (chkS4_chkR4 c)) as [E|[K _]]; [rewrite HJ in E; rewrite E in V; discriminate V|].
  rewrite <- HJ. exact K.
Qed.

Theorem ThmC_intro_O : forall J c, chkS4 c = J -> validJ J = true -> thmC_of J c : ThmC.
Proof.
  intros J c HJ V. apply (infer_tag O (sg (Fk (code (Pf J)) c)) thmC_nm (Sg (Fk (code (Pf J)) c)) D_ThmC).
  - apply sg_typed_one, HS.
  - exact HT.
  - eapply BigStep.typing.app2; [apply guard_of_pair|]. apply thmC_guard_hit; assumption.
Qed.

Theorem forged_ThmC_has_no_type : forall J c, chkS4 c <> J -> ~ thmC_of J c : ThmC.
Proof.
  intros J c Hne H. destruct (ThmC_holds_O _ H) as [J' [c' [E [_ [Hc _]]]]].
  apply (f_equal (fun t => match t with Fk (Sm (Fk Lf f)) _ => f | _ => Lf end)) in E.
  change (sg (Fk (code (Pf J)) c) = sg (Fk (code (Pf J')) c')) in E.
  pose proof (f_equal (fun t => match t with Fk (Sm (Fk Lf f)) (Fk _ (Fk _ (Fk _ (Fk P c)))) => Fk P c | _ => Lf end) E) as E3.
  change (Fk (code (Pf J)) c = Fk (code (Pf J')) c') in E3.
  pose proof (f_equal (fun t => match t with Fk P _ => P | _ => Lf end) E3) as E1.
  pose proof (f_equal (fun t => match t with Fk _ c => c | _ => Lf end) E3) as E2.
  change (code (Pf J) = code (Pf J')) in E1. change (c = c') in E2. subst c'.
  apply BigStep.identifiers.code_inj in E1.
  unfold Pf in E1. injection E1 as ->. exact (Hne Hc).
Qed.
End ThmCO.

(** ** rule2C and rule0C: as r137, reading J_i from inside the stored codes, building the new code *)
Definition gR2C : Combination := Eval cbv -[chkHF sg_read get_r get_l get_s jC mkC thmC_nm sg_nm sgtab] in
  to_tree (star "a"
   ((star "X" (star "p" (star "q"
      ((star "X1" (star "X2"
        ((star "t" (star "P"
          ((star "R"
             (Ref "R" ''* (BigStep.updates.tagger_t (Val thmC_nm)
                  @@ (BigStep.updates.tagger_t (fk (Val sg_nm)
                        (fk (Val mkC @@ Ref "R") (fk (sm (Ref "t")) (fk (Ref "P")
                            (fk (Val get_r @@ Ref "X1") (Val get_r @@ Ref "X2"))))))
                      @@ Val 'K))))
           @@ (Val chkHF @@ fk (Val sg_read @@ (Val ('K1 sgtab) @@ Ref "t"))
                 (fk (fk (Val jC @@ (Val get_l @@ Ref "X1")) (fk (Val jC @@ (Val get_l @@ Ref "X2")) (Val Lf)))
                     (fk (sm (Ref "t")) (fk (Ref "P") (fk (Val (hole 0)) (Val (hole 1))))))))))
         @@ (Val get_l @@ Ref "X") @@ (Val get_r @@ Ref "X"))))
       @@ CVt (Ref "p") @@ CVt (Ref "q")))))
    @@ (Val sg_read @@ (Val 'fst @@ Ref "a")) @@ (Val 'fst @@ (Val 'snd @@ Ref "a")) @@ (Val 'snd @@ (Val 'snd @@ Ref "a")))).

Lemma gR2C_eval : forall X J1 c1 J2 c2,
  gR2C @ (sg X '* (thmC_of J1 c1 '* thmC_of J2 c2)) ==> (rv X J1 J2 '* thmC_of (rv X J1 J2) (node X c1 c2)).
Proof.
  intros X J1 c1 J2 c2. rewrite <- (verd_node X J1 J2).
  set (v := thmC_of J1 c1 '* thmC_of J2 c2).
  pose proof (fst_pair (sg X) v) as F1. pose proof (snd_pair (sg X) v) as F2.
  pose proof (fst_pair (thmC_of J1 c1) (thmC_of J2 c2)) as F3.
  pose proof (snd_pair (thmC_of J1 c1) (thmC_of J2 c2)) as F4.
  unfold v in *.
  pose proof (sg_read_ok X) as D0.
  destruct (tagged_CV (Fk (code (Pf J1)) c1) thmC_nm) as (e1 & f1 & d1 & V1 & V2 & V3 & V4).
  destruct (tagged_CV (Fk (code (Pf J2)) c2) thmC_nm) as (e2 & f2 & d2 & W1 & W2 & W3 & W4).
  pose proof (get_l_spec (Fk (code (Pf J1)) c1)) as A1. pose proof (get_r_spec (Fk (code (Pf J1)) c1)) as B1.
  pose proof (get_l_spec (Fk (code (Pf J2)) c2)) as A2. pose proof (get_r_spec (Fk (code (Pf J2)) c2)) as B2.
  pose proof (jC_ok (code (Pf J1))) as P1. pose proof (jC_ok (code (Pf J2))) as P2. rewrite Jc_code in P1, P2.
  pose proof (get_l_spec X) as A0. pose proof (get_r_spec X) as B0.
  cbn [Lo Ro] in A1, B1, A2, B2.
  pose proof sgtab_read as T.
  pose proof (chkHF_ok tableT4 (L2 J1 J2) (node X (hole 0) (hole 1))) as K.
  change (chkHt tableT4 (L2 J1 J2) (node X (hole 0) (hole 1))) with (chkH (L2 J1 J2) (node X (hole 0) (hole 1))) in K.
  pose proof (mkC_ok (chkH (L2 J1 J2) (node X (hole 0) (hole 1)))) as M.
  unfold gR2C, L2, node, thmC_of, sg, hole in *. run.
Qed.

Definition rule2CC : Combination := comp gateP gR2C.
Lemma rule2CC_ok : sg_ok rule2CC = true. Proof. vm_compute. reflexivity. Qed.
Lemma rule2CC_inv : forall X J1 c1 J2 c2 w, rule2CC @ (sg X '* (thmC_of J1 c1 '* thmC_of J2 c2)) ==> w ->
  isFk (rv X J1 J2) = true /\ w = thmC_of (rv X J1 J2) (node X c1 c2).
Proof.
  intros X J1 c1 J2 c2 w H. unfold rule2CC in H. apply comp_iff in H as [m [Hm H]].
  pose proof (eval_deterministic _ _ Hm _ (gR2C_eval X J1 c1 J2 c2)) as ->. exact (gateP_inv _ _ _ H).
Qed.

Definition gR0C : Combination := Eval cbv -[chkHF sg_read get_r get_l mkC thmC_nm sg_nm sgtab] in
  to_tree (star "a"
   ((star "X"
      ((star "c"
         ((star "R"
            (Ref "R" ''* (BigStep.updates.tagger_t (Val thmC_nm)
                 @@ (BigStep.updates.tagger_t (fk (Val sg_nm) (fk (Val mkC @@ Ref "R") (Ref "c"))) @@ Val 'K))))
          @@ (Val chkHF @@ fk (Val sg_read @@ (Val ('K1 sgtab) @@ Ref "c")) (fk (Val Lf) (Ref "c")))))
       @@ fk (sm (Val get_l @@ Ref "X")) (fk (Val get_r @@ Ref "X") (fk (Val Lf) (Val Lf)))))
    @@ (Val sg_read @@ Ref "a"))).

Lemma gR0C_eval : forall X, gR0C @ sg X ==> (chkS4 (node X Lf Lf) '* thmC_of (chkS4 (node X Lf Lf)) (node X Lf Lf)).
Proof.
  intros X.
  pose proof (sg_read_ok X) as D0.
  pose proof (get_l_spec X) as A0. pose proof (get_r_spec X) as B0.
  pose proof sgtab_read as T.
  pose proof (chkHF_ok tableT4 Lf (node X Lf Lf)) as K.
  change (chkHt tableT4 Lf (node X Lf Lf)) with (chkS4 (node X Lf Lf)) in K.
  pose proof (mkC_ok (chkS4 (node X Lf Lf))) as M.
  unfold gR0C, node, thmC_of in *. unfold sg at 1. run.
Qed.

Definition rule0CC : Combination := comp gateP gR0C.
Lemma rule0CC_ok : sg_ok rule0CC = true. Proof. vm_compute. reflexivity. Qed.
Lemma rule0CC_inv : forall X w, rule0CC @ sg X ==> w ->
  isFk (chkS4 (node X Lf Lf)) = true /\ w = thmC_of (chkS4 (node X Lf Lf)) (node X Lf Lf).
Proof.
  intros X w H. unfold rule0CC in H. apply comp_iff in H as [m [Hm H]].
  pose proof (eval_deterministic _ _ Hm _ (gR0C_eval X)) as ->. exact (gateP_inv _ _ _ H).
Qed.

Definition ruleE2C : Combination := Eval cbv -[equal get_r get_l get_s sg_nm] in
  to_tree (star "n" (star "a" (star "U"
    ((star "x" (Val equal @@ Ref "U" @@ (BigStep.updates.lab (fk (Val sg_nm) (Ref "x")) ''* Val (ThmC '* ThmC))
        @@ Val (Sm ThmC) @@ Val Lf))
     @@ XU1)))).
Definition ruleEV2C (U : Combination) : Combination :=
  if combination_eq_dec U (Sg (R3c (PU1 U)) '* (ThmC '* ThmC)) then Sm ThmC else Lf.
Lemma ruleE2C_ok : forall m a U, ruleE2C @ m @r a @r U ==> ruleEV2C U.
Proof.
  intros m a U. unfold ruleEV2C, PU1, R3c, Sg.
  set (P0 := match Lo U with Sm P => P | _ => Lf end).
  pose proof (get_l_spec U) as A1. pose proof (get_s_spec (Lo U)) as A2.
  assert (A2b : get_s @ Lo U ==> P0) by (unfold P0; destruct (Lo U); exact A2). clear A2.
  pose proof (get_r_spec P0) as A3. pose proof (get_r_spec (Ro P0)) as A4.
  pose proof (get_r_spec (Ro (Ro P0))) as A5. pose proof (get_r_spec (Ro (Ro (Ro P0)))) as A6.
  pose proof (get_r_spec (Ro (Ro (Ro (Ro P0))))) as A7.
  set (x := Ro (Ro (Ro (Ro (Ro P0))))) in *.
  pose proof (equal_bt U ('label[Fk sg_nm x] '* (ThmC '* ThmC))) as E1. sp2 E1.
  destruct (combination_eq_dec U _); cbn [bt] in *; unfold ruleE2C, XU1, R3 in *; run.
Qed.

Definition ruleE0C : Combination := Eval cbv -[equal get_r sg_nm] in
  to_tree (star "n" (star "a" (star "U"
    (Val equal @@ Ref "U" @@ BigStep.updates.lab (fk (Val sg_nm) (R3 (Ref "U"))) @@ Val (Sm ThmC) @@ Val Lf)))).
Definition ruleEV0C (U : Combination) : Combination := if combination_eq_dec U (Sg (R3c U)) then Sm ThmC else Lf.
Lemma ruleE0C_ok : forall m a U, ruleE0C @ m @r a @r U ==> ruleEV0C U.
Proof.
  intros m a U. unfold ruleEV0C, R3c, Sg.
  pose proof (get_r_spec U) as A1. pose proof (get_r_spec (Ro U)) as A2. pose proof (get_r_spec (Ro (Ro U))) as A3.
  pose proof (equal_bt U ('label[Fk sg_nm (Ro (Ro (Ro U)))])) as E1. sp2 E1.
  destruct (combination_eq_dec U _); cbn [bt] in *; unfold ruleE0C, R3 in *; run.
Qed.

Definition rule2C_nm : Combination := Nat.iter 146 Sm Lf.
Definition rule0C_nm : Combination := Nat.iter 147 Sm Lf.
Definition D_rule2C : Combination := guard1 (sty rule2CC) '* ruleE2C.
Definition D_rule0C : Combination := guard1 (sty rule0CC) '* ruleE0C.
Definition rule2C : Combination := 'tagged[rule2CC, rule2C_nm].
Definition rule0C : Combination := 'tagged[rule0CC, rule0C_nm].

Theorem rule2C_eval : forall X J1 c1 J2 c2, isFk (rv X J1 J2) = true ->
  rule2C @ (sg X '* (thmC_of J1 c1 '* thmC_of J2 c2)) ==> thmC_of (rv X J1 J2) (node X c1 c2).
Proof.
  intros X J1 c1 J2 c2 Hf. unfold rule2C. apply tagged_eval. unfold rule2CC. apply comp_iff.
  eexists; split; [apply gR2C_eval|].
  destruct (rv X J1 J2) as [| |a b]; [discriminate|discriminate|apply gateP_fork].
Qed.
Theorem rule0C_eval : forall X, isFk (chkS4 (node X Lf Lf)) = true ->
  rule0C @ sg X ==> thmC_of (chkS4 (node X Lf Lf)) (node X Lf Lf).
Proof.
  intros X Hf. unfold rule0C. apply tagged_eval. unfold rule0CC. apply comp_iff.
  eexists; split; [apply gR0C_eval|].
  destruct (chkS4 (node X Lf Lf)) as [| |a b]; [discriminate|discriminate|apply gateP_fork].
Qed.

(** ** conclC : ThmC -> PropC, re-tagging the stored code *)
Definition conclCC : Combination := Eval cbv -[sg_read get_r get_l get_s propC_nm] in
  to_tree (star "p" (BigStep.updates.tagger_t (Val propC_nm) @@ (Val get_l @@ CVt (Ref "p")))).
Lemma conclCC_ok : sg_ok conclCC = true. Proof. vm_compute. reflexivity. Qed.
Lemma conclCC_eval : forall J c, conclCC @ thmC_of J c ==> propC_of J.
Proof.
  intros J c. destruct (tagged_CV (Fk (code (Pf J)) c) thmC_nm) as (e1 & f1 & d1 & V1 & V2 & V3 & V4).
  pose proof (get_l_spec (Fk (code (Pf J)) c)) as A1. cbn [Lo] in A1.
  unfold conclCC, thmC_of, propC_of in *. run.
Qed.
Definition conclCE : Combination := Eval cbv -[equal] in
  to_tree (star "n" (star "a" (star "U" (Val equal @@ Ref "U" @@ Val ThmC @@ Val (Sm PropC) @@ Val Lf)))).
Definition conclCEV (U : Combination) : Combination := if combination_eq_dec U ThmC then Sm PropC else Lf.
Lemma conclCE_ok : forall m a U, conclCE @ m @r a @r U ==> conclCEV U.
Proof.
  intros m a U. unfold conclCEV.
  pose proof (equal_bt U ThmC) as E1. sp2 E1.
  destruct (combination_eq_dec U _); cbn [bt] in *; unfold conclCE in *; run.
Qed.
Definition conclC_nm : Combination := Nat.iter 148 Sm Lf.
Definition D_conclC : Combination := guard1 (sty conclCC) '* conclCE.
Definition conclC : Combination := 'tagged[conclCC, conclC_nm].
Theorem conclC_eval : forall J c, conclC @ thmC_of J c ==> propC_of J.
Proof. intros. unfold conclC. apply tagged_eval, conclCC_eval. Qed.

(** ** Soundness and typing at any O declaring ThmC, Sg, PropC *)
Section CSound.
Variable O : Combination.
Hypothesis HT : declares_ThmC O.
Hypothesis HS : declares_Sg O.
Hypothesis HP : declares_PropC O.

Theorem rule2C_decl_sound : decl_sound O rule2C_nm D_rule2C.
Proof.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned O HS _ _ _ _ HC rule2CC_ok Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (ruleE2C_ok _ _ U)) as EU.
  unfold ruleEV2C in EU. destruct (combination_eq_dec U _) as [EU'|]; [|discriminate]. injection EU as EV. subst V.
  rewrite EU' in Hv. clear EU'.
  destruct (pair_type_inv O v _ _ Hv) as [x [v12 [-> [Hx H12]]]].
  apply (sg_value O HS) in Hx. subst x.
  destruct (pair_type_inv O v12 _ _ H12) as [v1 [v2 [-> [Hv1 Hv2]]]].
  destruct (ThmC_holds_O O HT HS HP v1 Hv1) as [J1 [c1 [-> [_ [H1 _]]]]].
  destruct (ThmC_holds_O O HT HS HP v2 Hv2) as [J2 [c2 [-> [_ [H2 _]]]]].
  apply evaln_eval in Hw. destruct (rule2CC_inv _ _ _ _ _ _ Hw) as [Hf ->].
  assert (E : chkS4 (node (R3c (PU1 U)) c1 c2) = rv (R3c (PU1 U)) J1 J2) by (rewrite chkS4_node, H1, H2; reflexivity).
  apply (ThmC_intro_O O HT HS); [exact E|].
  destruct (chkR4_sound _ _ (chkS4_chkR4 (node (R3c (PU1 U)) c1 c2))) as [E0|[_ V]];
    [rewrite E in E0; rewrite E0 in Hf; discriminate Hf|rewrite <- E; exact V].
Qed.

Theorem rule0C_decl_sound : decl_sound O rule0C_nm D_rule0C.
Proof.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned O HS _ _ _ _ HC rule0CC_ok Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (ruleE0C_ok _ _ U)) as EU.
  unfold ruleEV0C in EU. destruct (combination_eq_dec U _) as [EU'|]; [|discriminate]. injection EU as EV. subst V.
  rewrite EU' in Hv. apply (sg_value O HS) in Hv. subst v.
  apply evaln_eval in Hw. destruct (rule0CC_inv _ _ Hw) as [Hf ->].
  apply (ThmC_intro_O O HT HS); [reflexivity|].
  destruct (chkR4_sound _ _ (chkS4_chkR4 (node (R3c U) Lf Lf))) as [E0|[_ V]];
    [rewrite E0 in Hf; discriminate Hf|exact V].
Qed.

Theorem conclC_decl_sound : decl_sound O conclC_nm D_conclC.
Proof.
  intros k C U V c v w HC HE Hc Hv _ Hw.
  pose proof (carrier_pinned O HS _ _ _ _ HC conclCC_ok Hc) as ->.
  apply elim_of_inv in HE. pose proof (eval_deterministic _ _ HE _ (conclCE_ok _ _ U)) as EU.
  unfold conclCEV in EU. destruct (combination_eq_dec U _) as [->|]; [|discriminate]. injection EU as EV. subst V.
  destruct (ThmC_holds_O O HT HS HP v Hv) as [J [c' [-> [TP _]]]].
  apply evaln_eval in Hw. pose proof (eval_deterministic _ _ Hw _ (conclCC_eval J c')) as ->. exact TP.
Qed.

Hypothesis H2 : O @ rule2C_nm @r tp O ==> Sm D_rule2C.
Hypothesis H0 : O @ rule0C_nm @r tp O ==> Sm D_rule0C.
Hypothesis HC : O @ conclC_nm @r tp O ==> Sm D_conclC.

Theorem rule2C_typed : infer O @ rule2C ==> Sm ('label[rule2C_nm]).
Proof. exact (genRF_typed O HS rule2CC ruleE2C rule2C_nm rule2CC_ok H2). Qed.
Theorem rule0C_typed : infer O @ rule0C ==> Sm ('label[rule0C_nm]).
Proof. exact (genRF_typed O HS rule0CC ruleE0C rule0C_nm rule0CC_ok H0). Qed.
Theorem conclC_typed : infer O @ conclC ==> Sm ('label[conclC_nm]).
Proof. exact (genRF_typed O HS conclCC conclCE conclC_nm conclCC_ok HC). Qed.

Theorem rule2C_type : forall X, tp O @ 'label[rule2C_nm] @r (Sg X '* (ThmC '* ThmC)) ==> Sm ThmC.
Proof.
  intros X. eapply tp_abs; [exact H2|]. apply elim_of_fwd.
  pose proof (ruleE2C_ok rule2C_nm (tp O) (Sg X '* (ThmC '* ThmC))) as E. unfold ruleEV2C in E.
  destruct (combination_eq_dec _ _) as [_|n]; [exact E|contradiction n; reflexivity].
Qed.
Theorem rule0C_type : forall X, tp O @ 'label[rule0C_nm] @r Sg X ==> Sm ThmC.
Proof.
  intros X. eapply tp_abs; [exact H0|]. apply elim_of_fwd.
  pose proof (ruleE0C_ok rule0C_nm (tp O) (Sg X)) as E. unfold ruleEV0C in E.
  destruct (combination_eq_dec _ _) as [_|n]; [exact E|contradiction n; reflexivity].
Qed.
Theorem conclC_type : tp O @ 'label[conclC_nm] @r ThmC ==> Sm PropC.
Proof.
  eapply tp_abs; [exact HC|]. apply elim_of_fwd.
  pose proof (conclCE_ok conclC_nm (tp O) ThmC) as E. unfold conclCEV in E.
  destruct (combination_eq_dec _ _) as [_|n]; [exact E|contradiction n; reflexivity].
Qed.
Theorem conclC_app_typed : forall e, infer_expression O @ e ==> Sm ThmC ->
  infer_expression O @ Fk (Sm conclC) e ==> Sm PropC.
Proof. intros e H. eapply ie_fork; [apply ie_stem, conclC_typed|exact H|exact conclC_type]. Qed.

(** ** Replay, as r137 *)
Definition app2C (X e1 e2 : Combination) : Combination := Fk (Sm rule2C) (pairE (Sm (sg X)) (pairE e1 e2)).
Definition app0C (X : Combination) : Combination := Fk (Sm rule0C) (Sm (sg X)).
Definition goodC (c e : Combination) : Prop :=
  exists c', e ==> thmC_of (chkS4 c) c' /\ chkS4 c' = chkS4 c /\ infer_expression O @ e ==> Sm ThmC.

Lemma app2C_good : forall t P c e1 e2 A B, goodC A e1 -> goodC B e2 ->
  rv (Fk t P) (chkS4 A) (chkS4 B) = chkS4 c -> isFk (chkS4 c) = true -> goodC c (app2C (Fk t P) e1 e2).
Proof.
  intros t P c e1 e2 A B [a1 [E1 [K1 T1]]] [a2 [E2 [K2 T2]]] Hr Hf.
  exists (node (Fk t P) a1 a2). split; [|split].
  - eapply eval_pair; [apply eval_val|apply pairE_eval; [apply eval_val|apply pairE_eval; [exact E1|exact E2]]|].
    rewrite <- Hr. apply rule2C_eval. rewrite Hr. exact Hf.
  - rewrite chkS4_node, K1, K2. exact Hr.
  - eapply ie_fork; [apply ie_stem, rule2C_typed| |apply rule2C_type].
    apply pairE_typed; [apply ie_stem, sg_typed_one, HS|apply pairE_typed; assumption].
Qed.
Lemma app0C_good : forall X, isFk (chkS4 (node X Lf Lf)) = true -> goodC (node X Lf Lf) (app0C X).
Proof.
  intros X Hf. exists (node X Lf Lf). split; [|split; [reflexivity|]].
  - apply eval_arg_value with (v2 := sg X); [apply eval_val|]. apply rule0C_eval, Hf.
  - eapply ie_fork; [apply ie_stem, rule0C_typed|apply ie_stem, sg_typed_one, HS|apply rule0C_type].
Qed.
End CSound.

Definition dummyC : Combination := app0C dX.
Fixpoint replayC (c : Combination) : Combination :=
  match c with
  | Fk (Sm t) (Fk P (Fk c1 c2)) =>
      match isFk (chkS4 c1), isFk (chkS4 c2) with
      | true, true => app2C (Fk t P) (replayC c1) (replayC c2)
      | true, false => app2C (Fk t P) (replayC c1) dummyC
      | false, true => app2C (Fk t P) dummyC (replayC c2)
      | false, false => app0C (Fk t P)
      end
  | _ => Lf
  end.

Section ReplayC.
Variable O : Combination.
Hypothesis HT : declares_ThmC O.
Hypothesis HS : declares_Sg O.
Hypothesis HP : declares_PropC O.
Hypothesis H2 : O @ rule2C_nm @r tp O ==> Sm D_rule2C.
Hypothesis H0 : O @ rule0C_nm @r tp O ==> Sm D_rule0C.

Local Ltac bad H := unfold chkS4, chkH in H; cbn [chkHt] in H; discriminate H.
Theorem replayC_ok : forall c, isFk (chkS4 c) = true -> goodC O c (replayC c).
Proof.
  assert (DG : goodC O (node dX Lf Lf) dummyC) by (apply (app0C_good O HS H0); vm_compute; reflexivity).
  fix IH 1. intros c Hf.
  destruct c as [|u|h d]; [bad Hf|bad Hf|].
  destruct h as [|t|hx hy];
    [unfold chkS4, chkH in Hf; cbn [chkHt] in Hf; rewrite nthP_Lf in Hf; discriminate Hf| |bad Hf].
  destruct d as [|u|P cs]; [bad Hf|bad Hf|].
  destruct cs as [|u|c1 c2]; [bad Hf|bad Hf|].
  cbn [replayC].
  pose proof (chkS4_node (Fk t P) c1 c2) as Ec. unfold node in Ec. cbn [Lo Ro] in Ec. rewrite Ec in Hf.
  destruct (chkS4_dich c1) as [L1|F1]; destruct (chkS4_dich c2) as [L2|F2].
  - rewrite L1, L2 in *. cbn [isFk].
    assert (E0 : chkS4 (Fk (Sm t) (Fk P (Fk c1 c2))) = chkS4 (node (Fk t P) Lf Lf))
      by (rewrite Ec, chkS4_node; reflexivity).
    unfold goodC. rewrite E0. apply (app0C_good O HS H0). rewrite <- E0, Ec. exact Hf.
  - rewrite L1, F2 in *. cbn [isFk].
    apply (app2C_good O HS H2 t P _ _ _ _ c2 DG (IH c2 F2)); [|rewrite Ec; exact Hf].
    rewrite Ec. apply rv_anyL. exact Hf.
  - rewrite F1, L2 in *. cbn [isFk].
    apply (app2C_good O HS H2 t P _ _ _ c1 _ (IH c1 F1) DG); [|rewrite Ec; exact Hf].
    rewrite Ec. apply rv_anyR. exact Hf.
  - rewrite F1, F2. apply (app2C_good O HS H2 t P _ _ _ c1 c2 (IH c1 F1) (IH c2 F2)); [|rewrite Ec; exact Hf].
    rewrite Ec. reflexivity.
Qed.
End ReplayC.

(** ** The ontology O_R9 = O_R7 (r137) + PropC, ThmC, rule2C, rule0C, conclC *)
Definition rows_R9 : list (Combination * Combination) :=
  [(thmP_nm, D_ThmP); (rule2P_nm, D_rule2P); (rule0P_nm, D_rule0P); (prop_nm, D_Prop); (conclP_nm, D_conclP);
   (propC_nm, D_PropC); (thmC_nm, D_ThmC); (rule2C_nm, D_rule2C); (rule0C_nm, D_rule0C); (conclC_nm, D_conclC)].
Definition O_R9 : Combination := alt sg_entry (rows rows_R9).

Lemma rows_R9_partial : forall n, exists p, rows rows_R9 @ n ==> p.
Proof. intros n. destruct (appl_inv _ _ _ _ (rows_spec rows_R9 n Lf)) as [p [Hp _]]. eexists; exact Hp. Qed.

Lemma O_R9_inv : forall n a D, O_R9 @ n @r a ==> Sm D ->
  (exists x, n = Fk sg_nm x /\ D = D_Sg) \/ lookup rows_R9 n = Some D.
Proof.
  intros n a D H. unfold O_R9 in H.
  destruct (alt_inv _ _ _ _ _ H) as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
  - injection E as <-. left. exact (sg_entry_inv _ _ _ H1).
  - right. pose proof (eval_deterministic _ _ H2 _ (rows_spec _ n _)) as E.
    destruct (lookup rows_R9 n); cbn [opt] in E; [injection E as ->; reflexivity|discriminate].
Qed.

Local Ltac row9 n := unfold O_R9; apply alt_none; [apply sg_entry_miss; reflexivity|exact (rows_spec rows_R9 n (tp O_R9))].
Lemma O_R9_rowT : declares_ThmP O_R9. Proof. unfold declares_ThmP. row9 thmP_nm. Qed.
Lemma O_R9_row2 : O_R9 @ rule2P_nm @r tp O_R9 ==> Sm D_rule2P. Proof. row9 rule2P_nm. Qed.
Lemma O_R9_row0 : O_R9 @ rule0P_nm @r tp O_R9 ==> Sm D_rule0P. Proof. row9 rule0P_nm. Qed.
Lemma O_R9_rowP : declares_Prop O_R9. Proof. unfold declares_Prop. row9 prop_nm. Qed.
Lemma O_R9_rowC : O_R9 @ conclP_nm @r tp O_R9 ==> Sm D_conclP. Proof. row9 conclP_nm. Qed.
Lemma O_R9_rowPC : declares_PropC O_R9. Proof. unfold declares_PropC. row9 propC_nm. Qed.
Lemma O_R9_rowTC : declares_ThmC O_R9. Proof. unfold declares_ThmC. row9 thmC_nm. Qed.
Lemma O_R9_row2C : O_R9 @ rule2C_nm @r tp O_R9 ==> Sm D_rule2C. Proof. row9 rule2C_nm. Qed.
Lemma O_R9_row0C : O_R9 @ rule0C_nm @r tp O_R9 ==> Sm D_rule0C. Proof. row9 rule0C_nm. Qed.
Lemma O_R9_rowCC : O_R9 @ conclC_nm @r tp O_R9 ==> Sm D_conclC. Proof. row9 conclC_nm. Qed.

Lemma O_R9_Sg : declares_Sg O_R9.
Proof.
  intros x D. split.
  - intros H. destruct (O_R9_inv _ _ _ H) as [[x' [_ ->]]|E]; [reflexivity|discriminate E].
  - intros ->. unfold O_R9. apply alt_some; [apply sg_entry_hit|apply rows_R9_partial].
Qed.

Theorem O_R9_declares : declares_ThmP O_R9 /\ declares_Sg O_R9 /\ declares_Prop O_R9 /\
  declares_ThmC O_R9 /\ declares_PropC O_R9.
Proof. exact (conj O_R9_rowT (conj O_R9_Sg (conj O_R9_rowP (conj O_R9_rowTC O_R9_rowPC)))). Qed.

Theorem O_R9_sound : ontology_sound O_R9.
Proof.
  destruct O_R9_declares as [HT [HS [HP [HTC HPC]]]].
  intros n D H. destruct (O_R9_inv _ _ _ H) as [[x [-> ->]]|HL]; [apply sg_decl_sound|].
  apply r89.lookup_In in HL. unfold rows_R9 in HL. cbn [In] in HL.
  destruct HL as [HL|[HL|[HL|[HL|[HL|[HL|[HL|[HL|[HL|[HL|[]]]]]]]]]]]; injection HL as <- <-;
    [apply thmP_decl_sound|exact (rule2P_decl_sound O_R9 HT HS HP)|exact (rule0P_decl_sound O_R9 HT HS)
    |apply prop_decl_sound|exact (conclP_decl_sound O_R9 HT HS HP)
    |apply propC_decl_sound|apply thmC_decl_sound|exact (rule2C_decl_sound O_R9 HTC HS HPC)
    |exact (rule0C_decl_sound O_R9 HTC HS)|exact (conclC_decl_sound O_R9 HTC HS HPC)].
Qed.

Theorem typed_PropC_expressions_are_codes : forall e w, infer_expression O_R9 @ e ==> Sm PropC -> e ==> w ->
  exists J, w = 'tagged[code (Pf J), propC_nm] /\ decode (code (Pf J)) = Some (Pf J) /\ validJ J = true.
Proof.
  destruct O_R9_declares as [_ [_ [_ [_ HPC]]]]. intros e w H He.
  destruct (PropC_holds_O O_R9 HPC w (r91.expression_sound O_R9 O_R9_sound e w _ H He)) as [J [-> V]].
  exists J. split; [reflexivity|split; [apply BigStep.identifiers.decode_code|exact V]].
Qed.

Theorem typed_ThmC_expressions_are_theorems : forall e w, infer_expression O_R9 @ e ==> Sm ThmC -> e ==> w ->
  exists J c, w = thmC_of J c /\ chkS4 c = J /\ holdsJ J /\ validJ J = true.
Proof.
  destruct O_R9_declares as [_ [HS [_ [HTC HPC]]]]. intros e w H He.
  destruct (ThmC_holds_O O_R9 HTC HS HPC w (r91.expression_sound O_R9 O_R9_sound e w _ H He))
    as [J [c [-> [_ R]]]]. exists J, c. auto.
Qed.

(** ** Examples *)
Theorem propC_x0_typed : infer O_R9 @ propC_of J_x0 ==> Sm PropC.
Proof. apply (PropC_intro_O O_R9 O_R9_rowPC). reflexivity. Qed.
Theorem propC_bad_sort_untyped : ~ infer O_R9 @ propC_of (EqJ (Sm (Sm Lf)) 'I 'I) ==> Sm PropC.
Proof. apply (invalid_propC_has_no_type O_R9 O_R9_rowPC). reflexivity. Qed.

(** code_label does not apply to Pf J_x0: its name Fk pf_nm J_x0 is not concrete, so code uses its
    second label clause; decode inverts both. *)
Lemma pf_x0_name_not_concrete : concreteb (Fk pf_nm J_x0) = false. Proof. vm_compute. reflexivity. Qed.
Lemma code_pf_x0 : code (Pf J_x0) = Fk (Fk Lf 'K) (code (Fk pf_nm J_x0)).
Proof. apply BigStep.identifiers.code_label_coded, pf_x0_name_not_concrete. Qed.

Definition x0C : Combination := replayC r102.cert_x0'.
Theorem x0C_built : infer_expression O_R9 @ x0C ==> Sm ThmC /\ exists c', x0C ==> thmC_of J_x0 c'.
Proof.
  destruct O_R9_declares as [_ [HS [_ [HTC HPC]]]].
  destruct (replayC_ok O_R9 HS O_R9_row2C O_R9_row0C r102.cert_x0') as [c' [E [_ T]]];
    [rewrite cert_x0_check4; reflexivity|].
  rewrite cert_x0_check4 in E. split; [exact T|exists c'; exact E].
Qed.

(** KEY CHECK: the conclusion of the replayed x = x + 0 is tagged[code P, propC_nm] where P decodes
    back from the code and is exactly the type that r124 gives the proof p_x0 of x = x + 0. *)
Theorem conclC_x0 : infer_expression O_R9 @ Fk (Sm conclC) x0C ==> Sm PropC /\
  exists P, Fk (Sm conclC) x0C ==> 'tagged[code P, propC_nm] /\ decode (code P) = Some P /\
    P = Pf (EqJ sN 'I r102.plus0N) /\ infer r123.proof_ontology6 @ p_x0 ==> Sm P.
Proof.
  destruct x0C_built as [T [c' E]].
  split; [exact (conclC_app_typed O_R9 O_R9_Sg O_R9_rowCC _ T)|].
  exists (Pf J_x0). split; [|split; [apply BigStep.identifiers.decode_code|split; [reflexivity|]]].
  - eapply eval_pair; [apply eval_val|exact E|apply conclC_eval].
  - exact r124.x_eq_x_plus_0_PO6.
Qed.

(** A forged theorem: x = x + 0 paired with the empty certificate *)
Theorem forged_x0C_untyped : ~ infer O_R9 @ thmC_of J_x0 Lf ==> Sm ThmC.
Proof.
  destruct O_R9_declares as [_ [HS [_ [HTC HPC]]]]. apply (forged_ThmC_has_no_type O_R9 HTC HS HPC).
  intro E. unfold chkS4, chkH in E. cbn [chkHt] in E. discriminate E.
Qed.

From Stdlib Require Import NArith.
Eval vm_compute in (r99.nsize propC_guard, r99.nsize thmC_guard, r99.nsize coreC, r99.nsize rule2CC, r99.nsize rule0CC,
  r99.nsize conclCC, r99.nsize jC, r99.nsize mkC, r99.nsize code_p, r99.nsize decode_p).
Eval vm_compute in (r99.nsize prop_guard, r99.nsize thmP_guard, r99.nsize coreP, r99.nsize rule2PC, r99.nsize rule0PC,
  r99.nsize conclPC, r99.nsize jP, r99.nsize mkP).
Eval vm_compute in (r99.nsize (prop_of J_x0), r99.nsize (propC_of J_x0), r99.nsize J_x0).

Definition r139_results := (Jc_code, jC_ok, mkC_ok, propC_guard_ok, guard_D_PropC, propC_decl_sound,
  PropC_holds_O, PropC_intro_O, invalid_propC_has_no_type,
  (thmC_guard_hit, thmC_guard_inv, thmC_decl_sound, ThmC_holds_O, ThmC_intro_O, forged_ThmC_has_no_type),
  (rule2C_eval, rule0C_eval, conclC_eval, rule2C_decl_sound, rule0C_decl_sound, conclC_decl_sound),
  (rule2C_type, rule0C_type, conclC_type, conclC_app_typed, replayC_ok),
  (O_R9_declares, O_R9_sound, typed_PropC_expressions_are_codes, typed_ThmC_expressions_are_theorems),
  (propC_x0_typed, propC_bad_sort_untyped, pf_x0_name_not_concrete, code_pf_x0, x0C_built, conclC_x0, forged_x0C_untyped)).
Print Assumptions r139_results.
