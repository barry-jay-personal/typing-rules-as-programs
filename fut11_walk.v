(** * Futamura probe 11, part A: the bwalk over a set of rules.

    Barry (2026-11-24): use the MIX rules to define the constructors of
    [Optimise].  The four rules of [mix3] act on disjoint shapes of a
    node [S2[K1 a, f]] (once [K1 a] and [f] are walked):

      static   f = K1 b, a <> self_apply       K1 (a @ b)
      eta      f = I                           bwalk a
      pair     a = S2[I,K1 c], f = pairv s     bwalk (c @ s)
      unfold   a = Z b, f = pairv s            bwalk S2[K1 (b @ Z b), pairv s]

    so a set [R] of rules fixes the rewrite whatever the order of trial.
    [branch_statrec R] is [mix3] with each rule present or absent according to [R];
    an absent rule leaves the node as it is.  Each case program is
    [mix3]'s, with its fall-through made a parameter. *)

From Stdlib Require Import String List Bool.
Import ListNotations.
From BigStep Require Import tree typing functions fut_mix fut5_mix fut6_mix.
Open Scope string_scope.
Set Default Proof Using "Type".

Record rules := mk_rules { r_static : bool; r_eta : bool; r_pair : bool; r_unfold : bool }.

(** ** The programs *)

(** The residual node, delayed: [resid rec a f z = S2[K1 a, f]]. *)
Definition resid : Combination := Eval cbv in to_tree
  (star "rec" (star "a" (star "f" (star "z" ((''K @@ mkS (''K @@ Ref "a") (Ref "f")) @@ Ref "z"))))).

(** The static rule absent: [rule0 a b f z = S2[K1 a, f]]. *)
Definition rule0 : Combination := Eval cbv in to_tree
  (star "a" (star "b" (star "f" (star "z" ((''K @@ mkS (''K @@ Ref "a") (Ref "f")) @@ Ref "z"))))).

Definition zcaseN (nxt : Combination) : Combination := Eval cbn -[zshape_chk zapp] in to_tree
  (star "rec" (star "a" (star "f" (star "z"
    (op zshape_chk @@ (Val Lf @@ Ref "a" @@ Ref "f")
       @@ wait3T (Val zapp) (Ref "rec") (Ref "a") (Ref "f")
       @@ (op nxt @@ Ref "rec" @@ Ref "a" @@ Ref "f") @@ Ref "z"))))).

Definition pcaseN (nxt : Combination) : Combination := Eval cbn -[shape_chk pairapp rc rs] in to_tree
  (star "rec" (star "a" (star "f" (star "z"
    (op shape_chk @@ (Val Lf @@ Ref "a" @@ Ref "f")
       @@ wait3T (Val pairapp) (Ref "rec") (op rc @@ Ref "a") (op rs @@ Ref "f")
       @@ (op nxt @@ Ref "rec" @@ Ref "a" @@ Ref "f") @@ Ref "z"))))).

Definition idcaseN (nxt : Combination) : Combination := Eval cbn -[equal recapp] in to_tree
  (star "rec" (star "a" (star "f" (star "z"
    (op equal @@ Ref "f" @@ Val 'I @@ ''wait2[Val recapp, Ref "rec", Ref "a"]
       @@ (op nxt @@ Ref "rec" @@ Ref "a" @@ Ref "f") @@ Ref "z"))))).

Definition k1caseN (rl nxt : Combination) : Combination := Eval cbn -[get_k1] in to_tree
  (star "rec" (star "a" (star "f" (star "z"
    (''triage[op nxt @@ Ref "rec" @@ Ref "a" @@ Ref "f",
              star "b" (op rl @@ Ref "a" @@ Ref "b" @@ Ref "f"),
              Val ('K1 ('K1 Lf))] @@ (op get_k1 @@ Ref "f") @@ Ref "z"))))).

Definition simpN (kc : Combination) : Combination := Eval cbn -[get_k1] in to_tree
  (star "rec" (star "g" (star "f"
    (''triage[''K @@ mkS (Ref "g") (Ref "f"),
              star "a" (op kc @@ Ref "rec" @@ Ref "a" @@ Ref "f"),
              Val ('K1 ('K1 Lf))] @@ (op get_k1 @@ Ref "g") @@ Val Lf)))).

Definition simp2N (sp : Combination) : Combination := Eval cbn in to_tree
  (star "rec" (star "g" (star "y" (op sp @@ Ref "rec" @@ (Ref "rec" @@ Ref "g") @@ (Ref "rec" @@ Ref "y"))))).

Definition mixbN (s2 : Combination) : Combination := Eval cbn -[tri2] in to_tree
  (star "rec" (star "v"
    (''triage[Val Lf,
              star "u" (Val Lf @@ Ref "u"),
              star "x" (star "y"
                (''triage[''K @@ Ref "y",
                          star "g" (op s2 @@ Ref "rec" @@ Ref "g" @@ Ref "y"),
                          star "f0" (star "f1" (op tri2 @@ Ref "rec" @@ Ref "f0" @@ Ref "f1" @@ Ref "y"))]
                   @@ Ref "x"))]
       @@ Ref "v"))).

Definition zR (R : rules) : Combination := if r_unfold R then zcaseN resid else resid.
Definition pR (R : rules) : Combination := if r_pair R then pcaseN (zR R) else zR R.
Definition iR (R : rules) : Combination := if r_eta R then idcaseN (pR R) else pR R.
Definition kR (R : rules) : Combination := k1caseN (if r_static R then rule1 else rule0) (iR R).
Definition simpR (R : rules) : Combination := simpN (kR R).
Definition simp2R (R : rules) : Combination := simp2N (simpR R).
Definition mixbR (R : rules) : Combination := mixbN (simp2R R).

(** The bwalk over the rules [R]. *)
Definition branch_statrec (R : rules) : Combination := Z (mixbR R).

Definition R_mix : rules := mk_rules true true false false.
Definition R_mix2 : rules := mk_rules true true true false.
Definition R_mix3 : rules := mk_rules true true true true.

Theorem branch_statrec_concrete : forall R, concreteb (branch_statrec R) = true.
Proof. intros [[|] [|] [|] [|]]; vm_compute; reflexivity. Qed.

(** ** The specification *)

Inductive WALK (R : rules) : Combination -> Combination -> Prop :=
| W_leaf : WALK R Lf Lf
| W_stem : forall u, WALK R (Sm u) (Sm u)
| W_k1 : forall y, WALK R (Fk Lf y) (Fk Lf y)
| W_tri : forall f0 f1 y f1' y', WALK R f1 f1' -> WALK R y y' -> WALK R ('triage[f0,f1,y]) ('triage[f0,f1',y'])
| W_S : forall g f g' f' w, WALK R g g' -> WALK R f f' -> SIMPW R g' f' w -> WALK R ('S2[g,f]) w
with SIMPW (R : rules) : Combination -> Combination -> Combination -> Prop :=
| SW_no : forall g f, k1_of g = Lf -> SIMPW R g f ('S2[g,f])
| SW_static : forall a b c, r_static R = true -> a <> self_apply -> a @ b ==> c -> SIMPW R ('K1 a) ('K1 b) ('K1 c)
| SW_k1res : forall a b, r_static R = false \/ a = self_apply -> SIMPW R ('K1 a) ('K1 b) ('S2['K1 a, 'K1 b])
| SW_eta : forall a a', r_eta R = true -> WALK R a a' -> SIMPW R ('K1 a) 'I a'
| SW_pair : forall c s d w, r_pair R = true -> c @ s ==> d -> WALK R d w ->
    SIMPW R ('K1 ('S2['I,'K1 c])) (pairv s) w
| SW_unfold : forall b s c w, r_unfold R = true -> b @ Z b ==> c -> SIMPW R ('K1 c) (pairv s) w ->
    SIMPW R ('K1 (Z b)) (pairv s) w
| SW_other : forall a f, k1_of f = Lf -> (f = 'I -> r_eta R = false) ->
    (forall c s, a = 'S2['I,'K1 c] -> f = pairv s -> r_pair R = false) ->
    (forall b s, a = Z b -> f = pairv s -> r_unfold R = false) -> SIMPW R ('K1 a) f ('S2['K1 a, f]).

Scheme WALK_ind2 := Induction for WALK Sort Prop
with SIMPW_ind2 := Induction for SIMPW Sort Prop.

(** ** Every rewrite preserves every application *)

Theorem branch_statrec_ext : forall R v w, WALK R v w -> same_apps v w.
Proof.
  intros R.
  apply (WALK_ind2 R (fun v w _ => same_apps v w) (fun g f w _ => same_apps ('S2[g,f]) w)).
  - intros d x; tauto.
  - intros u d x; tauto.
  - intros y d x; tauto.
  - intros f0 f1 y f1' y' _ H1 _ H2 d x; split; intros H; inv_out H; try constructor;
      try (apply H1; assumption);
      match goal with H : eval (Fk (Fk _ _) _) _ |- _ => inv_out H end;
      eapply eval_appl; try (apply H2; eassumption); eassumption.
  - intros g f g' f' w _ Hg _ Hf _ Hs d x. rewrite <- (Hs d x). apply same_apps_S2; assumption.
  - intros g f _ d x; tauto.
  - intros a b c _ _ Hab d x; split; intros H.
    + inv_out H. match goal with H : eval (Fk (Fk _ _) _) _ |- _ =>
        destruct (eval_pair_inv _ _ _ H) as [p [q [Hp [Hq Hx]]]] end.
      inv_out Hp; inv_out Hq. pose proof (eval_deterministic _ _ Hx _ Hab) as ->; constructor.
    + inv_out H. apply eval_s. eapply eval_appl; [apply eval_k|]. eapply eval_appr; [apply eval_k|exact Hab].
  - intros a b _ d x; tauto.
  - intros a a' _ _ Ha d x; rewrite <- (Ha d x); split; intros H.
    + inv_out H. match goal with H : eval (Fk (Fk _ _) _) _ |- _ =>
        destruct (eval_pair_inv _ _ _ H) as [p [q [Hp [Hq Hx]]]] end.
      inv_out Hp. pose proof (eval_deterministic _ _ Hq _ (I_eval d)) as ->; exact Hx.
    + apply eval_s. eapply eval_appl; [apply eval_k|]. eapply eval_appr; [apply I_eval|exact H].
  - intros c s d w _ Hd _ Hw x v. rewrite (pair_rule_apps c s d x v Hd). apply Hw.
  - intros b s c w _ Hc _ Hw x v. rewrite (zpair_apps b s c x v Hc). apply Hw.
  - intros a f _ _ _ _ d x; tauto.
Qed.

(** ** The case programs compute their cases *)

Local Opaque equal get_k1 recapp k1app self_apply pairapp rc rs pair_comb shape_chk zshape_chk zapp read_Z rule1.

Definition case_ok (c : Combination) : Prop :=
  (forall r, exists p, c @ r ==> p) /\ (forall r a f, exists P, c @ r @r a @r f ==> P).

Lemma resid_val : forall r a f, resid @ r @r a @r f ==> 'K1 ('S2['K1 a, f]).
Proof. intros; unfold resid; ev2. Qed.

Lemma resid_ok : case_ok resid.
Proof. split; [intros r; unfold resid; eexists; ev2|intros r a f; eexists; apply resid_val]. Qed.

Lemma rule0_val : forall a b f, rule0 @ a @r b @r f ==> 'K1 ('S2['K1 a, f]).
Proof. intros; unfold rule0; ev2. Qed.

Lemma rule0_partial : forall a, exists p, rule0 @ a ==> p.
Proof. intros a; unfold rule0; eexists; ev2. Qed.

Local Opaque resid rule0.

Section Cases.
Set Default Proof Using "All".
Variable nxt : Combination.
Hypothesis Hok : case_ok nxt.

Lemma zcaseN_val_z : forall r b s, zcaseN nxt @ r @r Z b @r pairv s ==> 'wait3[zapp, r, Z b, pairv s].
Proof.
  intros r b s; unfold zcaseN.
  assert (Hm : matchb pat_zf (Fk (Z b) (pairv s)) = true) by (apply pat_zf_iff; eauto).
  pose proof (zshape_spec (Fk (Z b) (pairv s))) as He; rewrite Hm in He.
  destruct (proj2 Hok r (Z b) (pairv s)) as [P HP]. splitapp. ev2.
Qed.

Lemma zcaseN_val_other : forall r a f P, (forall b s, a = Z b -> f <> pairv s) ->
  nxt @ r @r a @r f ==> P -> zcaseN nxt @ r @r a @r f ==> P.
Proof.
  intros r a f P Hn HP; unfold zcaseN.
  assert (Hm : matchb pat_zf (Fk a f) = false).
  { destruct (matchb pat_zf (Fk a f)) eqn:E; [|reflexivity].
    apply pat_zf_iff in E as [b [s [Ea Ef]]]; destruct (Hn _ _ Ea Ef). }
  pose proof (zshape_spec (Fk a f)) as He; rewrite Hm in He. splitapp. ev2.
Qed.

Lemma zcaseN_ok : case_ok (zcaseN nxt).
Proof.
  split.
  - intros r; destruct (proj1 Hok r) as [q Hq]; unfold zcaseN; eexists; ev2.
  - intros r a f; destruct (matchb pat_zf (Fk a f)) eqn:E.
    + apply pat_zf_iff in E as [b [s [-> ->]]]; eexists; apply zcaseN_val_z.
    + destruct (proj2 Hok r a f) as [P HP]; exists P; apply zcaseN_val_other; [|exact HP].
      intros b s -> ->. assert (matchb pat_zf (Fk (Z b) (pairv s)) = true) by (apply pat_zf_iff; eauto).
      congruence.
Qed.

Lemma pcaseN_val_pair : forall r c s, pcaseN nxt @ r @r ('S2['I,'K1 c]) @r pairv s ==> 'wait3[pairapp, r, c, s].
Proof.
  intros r c s; unfold pcaseN.
  pose proof (rc_spec ('S2['I,'K1 c])) as Hc; rewrite rc_uncurry in Hc.
  pose proof (rs_spec (pairv s)) as Hs; rewrite rs_pairv in Hs.
  assert (Hm : matchb pat_af (Fk ('S2['I,'K1 c]) (pairv s)) = true) by (apply pat_af_iff; eauto).
  pose proof (shape_spec (Fk ('S2['I,'K1 c]) (pairv s))) as He; rewrite Hm in He.
  destruct (proj2 Hok r ('S2['I,'K1 c]) (pairv s)) as [P HP]. splitapp. ev2.
Qed.

Lemma pcaseN_val_other : forall r a f P, (forall c s, a = 'S2['I,'K1 c] -> f <> pairv s) ->
  nxt @ r @r a @r f ==> P -> pcaseN nxt @ r @r a @r f ==> P.
Proof.
  intros r a f P Hn HP; unfold pcaseN.
  pose proof (rc_spec a) as Hc; pose proof (rs_spec f) as Hs.
  assert (Hm : matchb pat_af (Fk a f) = false).
  { destruct (matchb pat_af (Fk a f)) eqn:E; [|reflexivity].
    apply pat_af_iff in E as [c [s' [Ea Ef]]]; destruct (Hn _ _ Ea Ef). }
  pose proof (shape_spec (Fk a f)) as He; rewrite Hm in He. splitapp. ev2.
Qed.

Lemma pcaseN_ok : case_ok (pcaseN nxt).
Proof.
  split.
  - intros r; destruct (proj1 Hok r) as [q Hq]; unfold pcaseN; eexists; ev2.
  - intros r a f; destruct (matchb pat_af (Fk a f)) eqn:E.
    + apply pat_af_iff in E as [c [s [-> ->]]]; eexists; apply pcaseN_val_pair.
    + destruct (proj2 Hok r a f) as [P HP]; exists P; apply pcaseN_val_other; [|exact HP].
      intros c s -> ->. assert (matchb pat_af (Fk ('S2['I,'K1 c]) (pairv s)) = true) by (apply pat_af_iff; eauto).
      congruence.
Qed.

Lemma idcaseN_val_I : forall r a, idcaseN nxt @ r @r a @r 'I ==> 'wait2[recapp, r, a].
Proof.
  intros r a; unfold idcaseN. pose proof (equal_eq 'I) as He.
  destruct (proj2 Hok r a 'I) as [P HP]. splitapp. ev2.
Qed.

Lemma idcaseN_val_other : forall r a f P, f <> 'I -> nxt @ r @r a @r f ==> P -> idcaseN nxt @ r @r a @r f ==> P.
Proof.
  intros r a f P Hf HP; unfold idcaseN. pose proof (equal_neq _ _ Hf) as He. splitapp. ev2.
Qed.

Lemma idcaseN_ok : case_ok (idcaseN nxt).
Proof.
  split.
  - intros r; destruct (proj1 Hok r) as [q Hq]; unfold idcaseN; eexists; ev2.
  - intros r a f; destruct (combination_eq_dec f 'I) as [->|E].
    + eexists; apply idcaseN_val_I.
    + destruct (proj2 Hok r a f) as [P HP]; exists P; apply idcaseN_val_other; assumption.
Qed.

Variable rl : Combination.
Hypothesis Hrl : forall a, exists p, rl @ a ==> p.

Lemma k1caseN_val_k1 : forall r a b P, rl @ a @r b @r ('K1 b) ==> P -> k1caseN rl nxt @ r @r a @r ('K1 b) ==> P.
Proof.
  intros r a b P H; unfold k1caseN. pose proof (get_k1_spec ('K1 b)) as Hg; cbn [k1_of] in Hg.
  destruct (proj2 Hok r a ('K1 b)) as [Q HQ]. splitapp. ev2.
Qed.

Lemma k1caseN_val_other : forall r a f P, k1_of f = Lf -> nxt @ r @r a @r f ==> P -> k1caseN rl nxt @ r @r a @r f ==> P.
Proof.
  intros r a f P Hk H; unfold k1caseN. pose proof (get_k1_spec f) as Hg; rewrite Hk in Hg.
  destruct (Hrl a) as [q Hq]. splitapp. ev2.
Qed.

Lemma k1caseN_partial : forall r, exists p, k1caseN rl nxt @ r ==> p.
Proof. intros r; destruct (proj1 Hok r) as [q Hq]; unfold k1caseN; eexists; ev2. Qed.

End Cases.

Local Opaque zcaseN pcaseN idcaseN k1caseN.

(** ** The cases at a set of rules *)

Section Rules.
Variable R : rules.

Lemma zR_ok : case_ok (zR R).
Proof. unfold zR; destruct (r_unfold R); [apply zcaseN_ok|]; apply resid_ok. Qed.

Lemma zR_z : forall r b s, r_unfold R = true -> zR R @ r @r Z b @r pairv s ==> 'wait3[zapp, r, Z b, pairv s].
Proof. intros r b s E; unfold zR; rewrite E; apply zcaseN_val_z, resid_ok. Qed.

Lemma zR_other : forall r a f, (forall b s, a = Z b -> f = pairv s -> r_unfold R = false) ->
  zR R @ r @r a @r f ==> 'K1 ('S2['K1 a, f]).
Proof.
  intros r a f Hn; unfold zR; destruct (r_unfold R) eqn:E; [|apply resid_val].
  apply zcaseN_val_other; [apply resid_ok| |apply resid_val].
  intros b s Ea Ef; specialize (Hn b s Ea Ef); congruence.
Qed.

Lemma pR_ok : case_ok (pR R).
Proof. unfold pR; destruct (r_pair R); [apply pcaseN_ok|]; apply zR_ok. Qed.

Lemma pR_pair : forall r c s, r_pair R = true -> pR R @ r @r ('S2['I,'K1 c]) @r pairv s ==> 'wait3[pairapp, r, c, s].
Proof. intros r c s E; unfold pR; rewrite E; apply pcaseN_val_pair, zR_ok. Qed.

Lemma pR_other : forall r a f P, (forall c s, a = 'S2['I,'K1 c] -> f = pairv s -> r_pair R = false) ->
  zR R @ r @r a @r f ==> P -> pR R @ r @r a @r f ==> P.
Proof.
  intros r a f P Hn HP; unfold pR; destruct (r_pair R) eqn:E; [|exact HP].
  apply pcaseN_val_other; [apply zR_ok| |exact HP].
  intros c s Ea Ef; specialize (Hn c s Ea Ef); congruence.
Qed.

Lemma iR_ok : case_ok (iR R).
Proof. unfold iR; destruct (r_eta R); [apply idcaseN_ok|]; apply pR_ok. Qed.

Lemma iR_I : forall r a, r_eta R = true -> iR R @ r @r a @r 'I ==> 'wait2[recapp, r, a].
Proof. intros r a E; unfold iR; rewrite E; apply idcaseN_val_I, pR_ok. Qed.

Lemma iR_other : forall r a f P, (f = 'I -> r_eta R = false) -> pR R @ r @r a @r f ==> P -> iR R @ r @r a @r f ==> P.
Proof.
  intros r a f P Hn HP; unfold iR; destruct (r_eta R) eqn:E; [|exact HP].
  apply idcaseN_val_other; [apply pR_ok| |exact HP].
  intros ->; specialize (Hn eq_refl); congruence.
Qed.

Lemma rl_partial : forall a, exists p, (if r_static R then rule1 else rule0) @ a ==> p.
Proof. destruct (r_static R); [apply rule1_partial|apply rule0_partial]. Qed.

Lemma kR_partial : forall r, exists p, kR R @ r ==> p.
Proof. intros r; unfold kR; apply k1caseN_partial; [apply iR_ok|apply rl_partial]. Qed.

Lemma kR_static : forall r a b, r_static R = true -> a <> self_apply ->
  kR R @ r @r a @r ('K1 b) ==> 'wait2[k1app, a, b].
Proof.
  intros r a b E Ha; unfold kR. apply k1caseN_val_k1; [apply iR_ok|apply rl_partial|].
  rewrite E; apply rule1_val_redex, Ha.
Qed.

Lemma kR_res : forall r a b, r_static R = false \/ a = self_apply ->
  kR R @ r @r a @r ('K1 b) ==> 'K1 ('S2['K1 a, 'K1 b]).
Proof.
  intros r a b H; unfold kR. apply k1caseN_val_k1; [apply iR_ok|apply rl_partial|].
  destruct (r_static R) eqn:E.
  - destruct H as [H| ->]; [discriminate|apply rule1_val_fix].
  - apply rule0_val.
Qed.

Lemma kR_other : forall r a f P, k1_of f = Lf -> iR R @ r @r a @r f ==> P -> kR R @ r @r a @r f ==> P.
Proof. intros r a f P Hk H; unfold kR; apply k1caseN_val_other; [apply iR_ok|apply rl_partial|exact Hk|exact H]. Qed.

End Rules.

Local Opaque zR pR iR kR.

Lemma simpR_no : forall R r g f, k1_of g = Lf -> simpR R @ r @r g @r f ==> 'S2[g,f].
Proof.
  intros R r g f Hk; unfold simpR, simpN. pose proof (get_k1_spec g) as Hg; rewrite Hk in Hg.
  destruct (kR_partial R r) as [q Hq]. ev2.
Qed.

Lemma simpR_k1 : forall R r a f P w, kR R @ r @r a @r f ==> P -> P @ Lf ==> w -> simpR R @ r @r ('K1 a) @r f ==> w.
Proof.
  intros R r a f P w H1 H2; unfold simpR, simpN. pose proof (get_k1_spec ('K1 a)) as Hg; cbn [k1_of] in Hg.
  destruct (kR_partial R r) as [q Hq]. splitapp. ev2.
Qed.

Lemma simpR_partial : forall R r, exists p, simpR R @ r ==> p.
Proof. intros R r; unfold simpR, simpN; destruct (kR_partial R r) as [q Hq]; eexists; ev2. Qed.

Local Opaque simpR.

Lemma branch_statrec_unfold : forall R v w, mixbR R @ branch_statrec R @r v ==> w -> branch_statrec R @ v ==> w.
Proof. intros; apply Z_unfold; assumption. Qed.

Lemma simp2R_eval : forall R g y g' y' w, branch_statrec R @ g ==> g' -> branch_statrec R @ y ==> y' ->
  simpR R @ branch_statrec R @r g' @r y' ==> w -> simp2R R @ branch_statrec R @r g @r y ==> w.
Proof. intros; unfold simp2R, simp2N; destruct (simpR_partial R (branch_statrec R)) as [q Hq]; splitapp; ev2. Qed.

Lemma tri2_evalR : forall R f0 f1 y f1' y', branch_statrec R @ f1 ==> f1' -> branch_statrec R @ y ==> y' ->
  tri2 @ branch_statrec R @r f0 @r f1 @r y ==> 'triage[f0, f1', y'].
Proof. intros; unfold tri2; ev2. Qed.

Lemma simp2R_partial : forall R r, exists p, simp2R R @ r ==> p.
Proof. intros R r; unfold simp2R, simp2N; destruct (simpR_partial R r) as [q Hq]; eexists; ev2. Qed.

Local Opaque simp2R tri2 branch_statrec.

Ltac walkpart R := destruct (simp2R_partial R (branch_statrec R)) as [q1 Hq1]; destruct (tri2_partial (branch_statrec R)) as [q2 Hq2].

Lemma branch_statrec_leaf : forall R, branch_statrec R @ Lf ==> Lf.
Proof. intros R; apply branch_statrec_unfold; unfold mixbR, mixbN; walkpart R; ev2. Qed.

Lemma branch_statrec_stem : forall R u, branch_statrec R @ Sm u ==> Sm u.
Proof. intros R u; apply branch_statrec_unfold; unfold mixbR, mixbN; walkpart R; ev2. Qed.

Lemma branch_statrec_k1 : forall R y, branch_statrec R @ ('K1 y) ==> ('K1 y).
Proof. intros R y; apply branch_statrec_unfold; unfold mixbR, mixbN; walkpart R; ev2. Qed.

Lemma branch_statrec_S : forall R g f w, simp2R R @ branch_statrec R @r g @r f ==> w -> branch_statrec R @ 'S2[g,f] ==> w.
Proof. intros R g f w H; apply branch_statrec_unfold; unfold mixbR, mixbN; walkpart R. splitapp; ev2. Qed.

Lemma branch_statrec_tri : forall R f0 f1 y w, tri2 @ branch_statrec R @r f0 @r f1 @r y ==> w -> branch_statrec R @ 'triage[f0,f1,y] ==> w.
Proof.
  intros R f0 f1 y w H; apply branch_statrec_unfold; unfold mixbR, mixbN; walkpart R.
  destruct (tri2_partial2 (branch_statrec R) f0) as [q3 Hq3]. splitapp; ev2.
Qed.

Lemma branch_statrec_pairv : forall R s, branch_statrec R @ pairv s ==> pairv s.
Proof.
  intros R s; unfold pairv at 1; apply branch_statrec_S; eapply simp2R_eval; [apply branch_statrec_k1|apply branch_statrec_stem|].
  eapply simpR_k1; [|apply eval_k].
  apply kR_other; [reflexivity|]. apply iR_other; [discriminate|].
  apply pR_other; [intros c s' E; discriminate E|].
  apply zR_other; intros b s' E; unfold Z in E; discriminate E.
Qed.

Theorem branch_statrec_complete : forall R v w, WALK R v w -> branch_statrec R @ v ==> w.
Proof.
  intros R.
  apply (WALK_ind2 R (fun v w _ => branch_statrec R @ v ==> w) (fun g f w _ => simpR R @ branch_statrec R @r g @r f ==> w)).
  - apply branch_statrec_leaf.
  - apply branch_statrec_stem.
  - apply branch_statrec_k1.
  - intros f0 f1 y f1' y' _ H1 _ H2; apply branch_statrec_tri, tri2_evalR; assumption.
  - intros g f g' f' w _ Hg _ Hf _ Hs; apply branch_statrec_S; eapply simp2R_eval; eassumption.
  - intros g f Hk; apply simpR_no, Hk.
  - intros a b c E Ha Hab; eapply simpR_k1; [apply kR_static; assumption|apply k1app_eval, Hab].
  - intros a b H; eapply simpR_k1; [apply kR_res, H|apply eval_k].
  - intros a a' E _ Ha; eapply simpR_k1;
      [apply kR_other; [reflexivity|apply iR_I, E]|apply recapp_eval, Ha].
  - intros c s d w E Hd _ Hw; eapply simpR_k1;
      [apply kR_other; [apply pairv_not_k1|apply iR_other; [intros F; discriminate F|apply pR_pair, E]]
      |eapply pairapp_eval; eassumption].
  - intros b s c w E Hc _ Hw; eapply simpR_k1;
      [apply kR_other; [apply pairv_not_k1|apply iR_other; [intros F; discriminate F|]]|].
    + apply pR_other; [intros c' s' F; destruct (Z_not_uncurry _ _ F)|apply zR_z, E].
    + eapply zapp_eval; [exact Hc|]. apply branch_statrec_S; eapply simp2R_eval; [apply branch_statrec_k1|apply branch_statrec_pairv|exact Hw].
  - intros a f Hk Hi Hp Hz; eapply simpR_k1;
      [apply kR_other; [exact Hk|apply iR_other; [exact Hi|apply pR_other; [exact Hp|apply zR_other, Hz]]]|apply eval_k].
Qed.
