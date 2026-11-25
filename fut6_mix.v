(** * Futamura probe 6, part A: mix with fixpoint unfolding under a pair.

    [mix3] extends [mix2] (fut5_mix.v) by one rewrite.  When a fixpoint
    [Z b] is applied to a pair whose first component is static,

      S2[K1 (Z b), pairv s] @ d = Z b @ (s '* d) = c @ (s '* d)
                                   where b @ Z b => c,

    so [S2[K1 (Z b), pairv s]] may be replaced by what [mix3] makes of
    [S2[K1 c, pairv s]].  When [c] is an uncurry form [S2[I,K1 h]] the
    pair rule then fires.  The rules for [S2[K1 a, f]], once [K1 a] and
    [f] are mixed, are tried in this order:

      f = K1 b                    static rule (a <> self_apply) / fixpoint guard
      f = I                       eta:  mix3 a
      a = S2[I,K1 c], f = pairv s pair rule: mix3 (value of c @ s)
      a = Z b, f = pairv s        unfolding: mix3 S2[K1 (value of b @ Z b), pairv s]
      otherwise                   residual S2[K1 a, f]

    Both the pair rule and the unfolding recognise their redex by a
    structural shape check ([chkc], fut5_mix.v); [b] is read off [Z b] by
    [read_Z]. *)

From Stdlib Require Import String List Bool.
Import ListNotations.
From BigStep Require Import tree typing functions fut_mix fut5_mix.
Open Scope string_scope.
Set Default Proof Using "Type".

(** ** Exact patterns and the shape of [Z b] *)

Fixpoint pexact (t : Combination) : pat :=
  match t with Lf => PLf | Sm u => PSm (pexact u) | Fk a b => PFk (pexact a) (pexact b) end.

Lemma matchb_pexact : forall t u, matchb (pexact t) u = true -> u = t.
Proof.
  induction t as [|t IH|t1 IH1 t2 IH2]; intros [|u|u1 u2]; cbn; intros H; try discriminate; auto.
  - rewrite (IH u H); reflexivity.
  - apply andb_prop in H as [H1 H2]; rewrite (IH1 u1 H1), (IH2 u2 H2); reflexivity.
Qed.

Lemma matchb_pexact_refl : forall t, matchb (pexact t) t = true.
Proof. induction t as [|t IH|t1 IH1 t2 IH2]; cbn; auto. rewrite IH1, IH2; reflexivity. Qed.

Lemma m_fk : forall p q t, matchb (PFk p q) t = true ->
  exists t1 t2, t = Fk t1 t2 /\ matchb p t1 = true /\ matchb q t2 = true.
Proof. intros p q [|u|t1 t2] H; cbn in H; try discriminate. apply andb_prop in H; eauto. Qed.
Lemma m_sm : forall p t, matchb (PSm p) t = true -> exists u, t = Sm u /\ matchb p u = true.
Proof. intros p [|u|t1 t2] H; cbn in H; try discriminate; eauto. Qed.
Lemma m_lf : forall t, matchb PLf t = true -> t = Lf.
Proof. intros [|u|t1 t2] H; cbn in H; try discriminate; auto. Qed.

Ltac mdec := repeat match goal with
  | H : matchb (PFk _ _) _ = true |- _ => apply m_fk in H as [? [? [? [? ?]]]]; subst
  | H : matchb (PSm _) _ = true |- _ => apply m_sm in H as [? [? ?]]; subst
  | H : matchb PLf _ = true |- _ => apply m_lf in H; subst
  | H : matchb (pexact _) _ = true |- _ => apply matchb_pexact in H; subst
  | H : matchb PAny _ = true |- _ => clear H
  end.

(** [Z b = S2[S2[K1 self_apply, K1 (S2[K1 b, bz])], I]]. *)
Definition pat_Z : pat :=
  PFk (PSm (PFk (PSm (PFk PLf (pexact self_apply))) (PFk PLf (PFk (PSm (PFk PLf PAny)) (pexact bz)))))
      (pexact 'I).
Definition pat_zf : pat := PFk pat_Z pat_f.

Lemma pat_zf_iff : forall a f, matchb pat_zf (Fk a f) = true <-> exists b s, a = Z b /\ f = pairv s.
Proof.
  intros a f; split.
  - intros H; cbn [matchb pat_zf] in H; apply andb_prop in H as [Ha Hf].
    exists (read_Z_fn a), (rs_fn f); split.
    + unfold pat_Z in Ha; mdec; reflexivity.
    + apply pat_f_sound, Hf.
  - intros [b [s [-> ->]]]; cbn [matchb pat_zf]; apply andb_true_intro; split; [|reflexivity].
    unfold pat_Z, Z; cbn [matchb]; rewrite !matchb_pexact_refl; reflexivity.
Qed.

Definition zshape_chk : Combination := Eval cbv in chkc pat_zf.

Lemma zshape_spec : forall t, zshape_chk @ t ==> (if matchb pat_zf t then 'K else 'KI).
Proof. exact (chk_spec pat_zf). Qed.

Lemma Z_not_uncurry : forall b c, Z b <> 'S2['I,'K1 c].
Proof. intros b c E; unfold Z in E; discriminate E. Qed.

(** ** The program *)

(** Delayed unfolding: [zapp rec a f z = rec (S2[K1 (read_Z a @ a), f])]. *)
Definition zapp : Combination := Eval cbn -[read_Z] in to_tree
  (star "rec" (star "a" (star "f" (star "z"
    (Ref "rec" @@ ''S2[''K1 (op read_Z @@ Ref "a" @@ Ref "a"), Ref "f"]))))).

Definition zcase : Combination := Eval cbn -[zshape_chk zapp] in to_tree
  (star "rec" (star "a" (star "f" (star "z"
    (op zshape_chk @@ (Val Lf @@ Ref "a" @@ Ref "f")
       @@ wait3T (Val zapp) (Ref "rec") (Ref "a") (Ref "f")
       @@ (''K @@ mkS (''K @@ Ref "a") (Ref "f")) @@ Ref "z"))))).

Definition pcase6 : Combination := Eval cbn -[shape_chk pairapp rc rs zcase] in to_tree
  (star "rec" (star "a" (star "f" (star "z"
    (op shape_chk @@ (Val Lf @@ Ref "a" @@ Ref "f")
       @@ wait3T (Val pairapp) (Ref "rec") (op rc @@ Ref "a") (op rs @@ Ref "f")
       @@ (op zcase @@ Ref "rec" @@ Ref "a" @@ Ref "f") @@ Ref "z"))))).

Definition idcase6 : Combination := Eval cbn -[equal recapp pcase6] in to_tree
  (star "rec" (star "a" (star "f" (star "z"
    (op equal @@ Ref "f" @@ Val 'I @@ ''wait2[Val recapp, Ref "rec", Ref "a"]
       @@ (op pcase6 @@ Ref "rec" @@ Ref "a" @@ Ref "f") @@ Ref "z"))))).

Definition k1case6 : Combination := Eval cbn -[get_k1 idcase6 rule1] in to_tree
  (star "rec" (star "a" (star "f" (star "z"
    (''triage[op idcase6 @@ Ref "rec" @@ Ref "a" @@ Ref "f",
              star "b" (op rule1 @@ Ref "a" @@ Ref "b" @@ Ref "f"),
              Val ('K1 ('K1 Lf))] @@ (op get_k1 @@ Ref "f") @@ Ref "z"))))).

Definition simp6 : Combination := Eval cbn -[get_k1 k1case6] in to_tree
  (star "rec" (star "g" (star "f"
    (''triage[''K @@ mkS (Ref "g") (Ref "f"),
              star "a" (op k1case6 @@ Ref "rec" @@ Ref "a" @@ Ref "f"),
              Val ('K1 ('K1 Lf))] @@ (op get_k1 @@ Ref "g") @@ Val Lf)))).

Definition simp26 : Combination := Eval cbn -[simp6] in to_tree
  (star "rec" (star "g" (star "y" (op simp6 @@ Ref "rec" @@ (Ref "rec" @@ Ref "g") @@ (Ref "rec" @@ Ref "y"))))).

Definition mixb3 : Combination := Eval cbn -[simp26 tri2] in to_tree
  (star "rec" (star "v"
    (''triage[Val Lf,
              star "u" (Val Lf @@ Ref "u"),
              star "x" (star "y"
                (''triage[''K @@ Ref "y",
                          star "g" (op simp26 @@ Ref "rec" @@ Ref "g" @@ Ref "y"),
                          star "f0" (star "f1" (op tri2 @@ Ref "rec" @@ Ref "f0" @@ Ref "f1" @@ Ref "y"))]
                   @@ Ref "x"))]
       @@ Ref "v"))).

Definition mix3 : Combination := Z mixb3.

Theorem mix3_concrete : concreteb mix3 = true. Proof. vm_compute; reflexivity. Qed.

(** ** The specification *)

Inductive MIX3 : Combination -> Combination -> Prop :=
| M3_leaf : MIX3 Lf Lf
| M3_stem : forall u, MIX3 (Sm u) (Sm u)
| M3_k1 : forall y, MIX3 (Fk Lf y) (Fk Lf y)
| M3_tri : forall f0 f1 y f1' y', MIX3 f1 f1' -> MIX3 y y' -> MIX3 ('triage[f0,f1,y]) ('triage[f0,f1',y'])
| M3_S : forall g f g' f' w, MIX3 g g' -> MIX3 f f' -> SIMP3 g' f' w -> MIX3 ('S2[g,f]) w
with SIMP3 : Combination -> Combination -> Combination -> Prop :=
| S3_no : forall g f, k1_of g = Lf -> SIMP3 g f ('S2[g,f])
| S3_redex : forall a b c, a <> self_apply -> a @ b ==> c -> SIMP3 ('K1 a) ('K1 b) ('K1 c)
| S3_fix : forall b, SIMP3 ('K1 self_apply) ('K1 b) ('S2['K1 self_apply, 'K1 b])
| S3_eta : forall a a', MIX3 a a' -> SIMP3 ('K1 a) 'I a'
| S3_pair : forall c s d w, c @ s ==> d -> MIX3 d w -> SIMP3 ('K1 ('S2['I,'K1 c])) (pairv s) w
| S3_zpair : forall b s c w, b @ Z b ==> c -> SIMP3 ('K1 c) (pairv s) w -> SIMP3 ('K1 (Z b)) (pairv s) w
| S3_other : forall a f, k1_of f = Lf -> f <> 'I ->
    (forall c s, a = 'S2['I,'K1 c] -> f <> pairv s) ->
    (forall b s, a = Z b -> f <> pairv s) -> SIMP3 ('K1 a) f ('S2['K1 a, f]).

Scheme MIX3_ind2 := Induction for MIX3 Sort Prop
with SIMP3_ind2 := Induction for SIMP3 Sort Prop.

(** ** Every rewrite preserves every application *)

Lemma zpair_apps : forall b s c x v, b @ Z b ==> c ->
  ('S2['K1 (Z b), pairv s] @ x ==> v <-> 'S2['K1 c, pairv s] @ x ==> v).
Proof.
  intros b s c x v Hc; split; intros H;
    destruct (s2_inv _ _ _ _ H) as [p1 [q1 [Hp1 [Hq1 H1]]]]; inv_out Hp1;
    pose proof (eval_deterministic _ _ Hq1 _ (pairv_apply s x)) as ->;
    apply eval_s; (eapply eval_appl; [apply eval_k|]); (eapply eval_appr; [apply pairv_apply|]).
  - apply Z_unfold_inv in H1. destruct (appl_inv _ _ _ _ H1) as [w [Hw H2]].
    pose proof (eval_deterministic _ _ Hw _ Hc) as ->; exact H2.
  - apply Z_unfold; eapply eval_appl; [exact Hc|exact H1].
Qed.

Theorem mix3_ext : forall v w, MIX3 v w -> same_apps v w.
Proof.
  apply (MIX3_ind2 (fun v w _ => same_apps v w) (fun g f w _ => same_apps ('S2[g,f]) w)).
  - intros d x; tauto.
  - intros u d x; tauto.
  - intros y d x; tauto.
  - intros f0 f1 y f1' y' _ H1 _ H2 d x; split; intros H; inv_out H; try constructor;
      try (apply H1; assumption);
      match goal with H : eval (Fk (Fk _ _) _) _ |- _ => inv_out H end;
      eapply eval_appl; try (apply H2; eassumption); eassumption.
  - intros g f g' f' w _ Hg _ Hf _ Hs d x. rewrite <- (Hs d x). apply same_apps_S2; assumption.
  - intros g f _ d x; tauto.
  - intros a b c _ Hab d x; split; intros H.
    + inv_out H. match goal with H : eval (Fk (Fk _ _) _) _ |- _ =>
        destruct (eval_pair_inv _ _ _ H) as [p [q [Hp [Hq Hx]]]] end.
      inv_out Hp; inv_out Hq. pose proof (eval_deterministic _ _ Hx _ Hab) as ->; constructor.
    + inv_out H. apply eval_s. eapply eval_appl; [apply eval_k|]. eapply eval_appr; [apply eval_k|exact Hab].
  - intros b d x; tauto.
  - intros a a' _ Ha d x; rewrite <- (Ha d x); split; intros H.
    + inv_out H. match goal with H : eval (Fk (Fk _ _) _) _ |- _ =>
        destruct (eval_pair_inv _ _ _ H) as [p [q [Hp [Hq Hx]]]] end.
      inv_out Hp. pose proof (eval_deterministic _ _ Hq _ (I_eval d)) as ->; exact Hx.
    + apply eval_s. eapply eval_appl; [apply eval_k|]. eapply eval_appr; [apply I_eval|exact H].
  - intros c s d w Hd _ Hw x v. rewrite (pair_rule_apps c s d x v Hd). apply Hw.
  - intros b s c w Hc _ Hw x v. rewrite (zpair_apps b s c x v Hc). apply Hw.
  - intros a f _ _ _ _ d x; tauto.
Qed.

(** ** mix3 computes its specification *)

Lemma zapp_eval : forall r b f z c w, b @ Z b ==> c -> r @ 'S2['K1 c, f] ==> w ->
  'wait3[zapp, r, Z b, f] @ z ==> w.
Proof.
  intros r b f z c w Hc Hw; apply wait3_eval.
  pose proof (read_Z_eval (Z b)) as Hr; rewrite read_Z_Z in Hr.
  Local Opaque read_Z. unfold zapp; ev2.
Qed.

Local Opaque equal get_k1 recapp k1app self_apply pairapp rc rs pair_comb shape_chk zshape_chk zapp read_Z.

Lemma zcase_val_z : forall r b s, zcase @ r @r Z b @r pairv s ==> 'wait3[zapp, r, Z b, pairv s].
Proof.
  intros r b s; unfold zcase.
  assert (Hm : matchb pat_zf (Fk (Z b) (pairv s)) = true) by (apply pat_zf_iff; eauto).
  pose proof (zshape_spec (Fk (Z b) (pairv s))) as He; rewrite Hm in He.
  ev2.
Qed.

Lemma zcase_val_other : forall r a f, (forall b s, a = Z b -> f <> pairv s) ->
  zcase @ r @r a @r f ==> ('K1 ('S2['K1 a, f])).
Proof.
  intros r a f Hn; unfold zcase.
  assert (Hm : matchb pat_zf (Fk a f) = false).
  { destruct (matchb pat_zf (Fk a f)) eqn:E; [|reflexivity].
    apply pat_zf_iff in E as [b [s [Ea Ef]]]; destruct (Hn _ _ Ea Ef). }
  pose proof (zshape_spec (Fk a f)) as He; rewrite Hm in He. ev2.
Qed.

Lemma zcase_total : forall r a f, exists P, zcase @ r @r a @r f ==> P.
Proof.
  intros r a f; destruct (matchb pat_zf (Fk a f)) eqn:E.
  - apply pat_zf_iff in E as [b [s [-> ->]]]; eexists; apply zcase_val_z.
  - eexists; apply zcase_val_other. intros b s -> ->.
    assert (matchb pat_zf (Fk (Z b) (pairv s)) = true) by (apply pat_zf_iff; eauto). congruence.
Qed.

Lemma zcase_partial : forall r, exists p, zcase @ r ==> p.
Proof. intros r; unfold zcase; eexists; ev2. Qed.

Local Opaque zcase.

Lemma pcase6_val_pair : forall r c s, pcase6 @ r @r ('S2['I,'K1 c]) @r pairv s ==> 'wait3[pairapp, r, c, s].
Proof.
  intros r c s; unfold pcase6.
  pose proof (rc_spec ('S2['I,'K1 c])) as Hc; rewrite rc_uncurry in Hc.
  pose proof (rs_spec (pairv s)) as Hs; rewrite rs_pairv in Hs.
  assert (Hm : matchb pat_af (Fk ('S2['I,'K1 c]) (pairv s)) = true) by (apply pat_af_iff; eauto).
  pose proof (shape_spec (Fk ('S2['I,'K1 c]) (pairv s))) as He; rewrite Hm in He.
  destruct (zcase_total r ('S2['I,'K1 c]) (pairv s)) as [P HP]. splitapp. ev2.
Qed.

Lemma pcase6_val_other : forall r a f P, (forall c s, a = 'S2['I,'K1 c] -> f <> pairv s) ->
  zcase @ r @r a @r f ==> P -> pcase6 @ r @r a @r f ==> P.
Proof.
  intros r a f P Hn HP; unfold pcase6.
  pose proof (rc_spec a) as Hc; pose proof (rs_spec f) as Hs.
  assert (Hm : matchb pat_af (Fk a f) = false).
  { destruct (matchb pat_af (Fk a f)) eqn:E; [|reflexivity].
    apply pat_af_iff in E as [c [s' [Ea Ef]]]; destruct (Hn _ _ Ea Ef). }
  pose proof (shape_spec (Fk a f)) as He; rewrite Hm in He. splitapp. ev2.
Qed.

Lemma pcase6_total : forall r a f, exists P, pcase6 @ r @r a @r f ==> P.
Proof.
  intros r a f; destruct (matchb pat_af (Fk a f)) eqn:E.
  - apply pat_af_iff in E as [c [s [-> ->]]]; eexists; apply pcase6_val_pair.
  - destruct (zcase_total r a f) as [P HP]; exists P; apply pcase6_val_other; [|exact HP].
    intros c s -> ->. assert (matchb pat_af (Fk ('S2['I,'K1 c]) (pairv s)) = true) by (apply pat_af_iff; eauto).
    congruence.
Qed.

Lemma pcase6_partial : forall r, exists p, pcase6 @ r ==> p.
Proof. intros r; unfold pcase6; destruct (zcase_partial r) as [q Hq]; eexists; ev2. Qed.

Local Opaque pcase6.

Lemma idcase6_val_I : forall r a, idcase6 @ r @r a @r 'I ==> 'wait2[recapp, r, a].
Proof.
  intros r a; unfold idcase6. pose proof (equal_eq 'I) as He.
  destruct (pcase6_total r a 'I) as [P HP]. splitapp. ev2.
Qed.

Lemma idcase6_val_other : forall r a f P, f <> 'I -> pcase6 @ r @r a @r f ==> P -> idcase6 @ r @r a @r f ==> P.
Proof.
  intros r a f P Hf HP; unfold idcase6. pose proof (equal_neq _ _ Hf) as He. splitapp. ev2.
Qed.

Lemma idcase6_partial : forall r, exists p, idcase6 @ r ==> p.
Proof. intros r; unfold idcase6; destruct (pcase6_partial r) as [q Hq]; eexists; ev2. Qed.

Local Opaque idcase6 rule1.

Lemma k1case6_val_k1 : forall r a b P, rule1 @ a @r b @r ('K1 b) ==> P -> k1case6 @ r @r a @r ('K1 b) ==> P.
Proof.
  intros r a b P H; unfold k1case6. pose proof (get_k1_spec ('K1 b)) as Hg; cbn [k1_of] in Hg.
  destruct (pcase6_total r a ('K1 b)) as [Q HQ].
  pose proof (idcase6_val_other r a _ _ (K1_not_I b) HQ) as Hi. splitapp. ev2.
Qed.

Lemma k1case6_val_other : forall r a f P, k1_of f = Lf -> idcase6 @ r @r a @r f ==> P -> k1case6 @ r @r a @r f ==> P.
Proof.
  intros r a f P Hk H; unfold k1case6. pose proof (get_k1_spec f) as Hg; rewrite Hk in Hg.
  destruct (rule1_partial a) as [q Hq]. splitapp. ev2.
Qed.

Lemma k1case6_partial : forall r, exists p, k1case6 @ r ==> p.
Proof. intros r; unfold k1case6; destruct (idcase6_partial r) as [q Hq]; eexists; ev2. Qed.

Local Opaque k1case6.

Lemma simp6_no : forall r g f, k1_of g = Lf -> simp6 @ r @r g @r f ==> 'S2[g,f].
Proof.
  intros r g f Hk; unfold simp6. pose proof (get_k1_spec g) as Hg; rewrite Hk in Hg.
  destruct (k1case6_partial r) as [q Hq]. ev2.
Qed.

Lemma simp6_k1 : forall r a f P w, k1case6 @ r @r a @r f ==> P -> P @ Lf ==> w -> simp6 @ r @r ('K1 a) @r f ==> w.
Proof.
  intros r a f P w H1 H2; unfold simp6. pose proof (get_k1_spec ('K1 a)) as Hg; cbn [k1_of] in Hg.
  destruct (k1case6_partial r) as [q Hq]. splitapp. ev2.
Qed.

Lemma simp6_partial : forall r, exists p, simp6 @ r ==> p.
Proof. intros r; unfold simp6; destruct (k1case6_partial r) as [q Hq]; eexists; ev2. Qed.

Local Opaque simp6.

Lemma mix3_unfold : forall v w, mixb3 @ mix3 @r v ==> w -> mix3 @ v ==> w.
Proof. intros; apply Z_unfold; assumption. Qed.

Lemma simp26_eval : forall g y g' y' w, mix3 @ g ==> g' -> mix3 @ y ==> y' -> simp6 @ mix3 @r g' @r y' ==> w ->
  simp26 @ mix3 @r g @r y ==> w.
Proof. intros; unfold simp26; destruct (simp6_partial mix3) as [q Hq]; splitapp; ev2. Qed.

Lemma tri2_eval6 : forall f0 f1 y f1' y', mix3 @ f1 ==> f1' -> mix3 @ y ==> y' ->
  tri2 @ mix3 @r f0 @r f1 @r y ==> 'triage[f0, f1', y'].
Proof. intros; unfold tri2; ev2. Qed.

Lemma simp26_partial : forall r, exists p, simp26 @ r ==> p.
Proof. intros r; unfold simp26; destruct (simp6_partial r) as [q Hq]; eexists; ev2. Qed.

Local Opaque simp26 tri2 mix3.

Ltac mixpart6 := destruct (simp26_partial mix3) as [q1 Hq1]; destruct (tri2_partial mix3) as [q2 Hq2].

Lemma mix3_leaf : mix3 @ Lf ==> Lf.
Proof. apply mix3_unfold; unfold mixb3; mixpart6; ev2. Qed.

Lemma mix3_stem : forall u, mix3 @ Sm u ==> Sm u.
Proof. intros; apply mix3_unfold; unfold mixb3; mixpart6; ev2. Qed.

Lemma mix3_k1 : forall y, mix3 @ ('K1 y) ==> ('K1 y).
Proof. intros; apply mix3_unfold; unfold mixb3; mixpart6; ev2. Qed.

Lemma mix3_S : forall g f w, simp26 @ mix3 @r g @r f ==> w -> mix3 @ 'S2[g,f] ==> w.
Proof. intros g f w H; apply mix3_unfold; unfold mixb3; mixpart6. splitapp; ev2. Qed.

Lemma mix3_tri : forall f0 f1 y w, tri2 @ mix3 @r f0 @r f1 @r y ==> w -> mix3 @ 'triage[f0,f1,y] ==> w.
Proof.
  intros f0 f1 y w H; apply mix3_unfold; unfold mixb3; mixpart6.
  destruct (tri2_partial2 mix3 f0) as [q3 Hq3]. splitapp; ev2.
Qed.

Lemma uncurry_not_pairv_head : forall x c, 'S1 x <> 'S2['I,'K1 c]. Proof. discriminate. Qed.

Lemma mix3_pairv : forall s, mix3 @ pairv s ==> pairv s.
Proof.
  intros s; unfold pairv at 1; apply mix3_S; eapply simp26_eval; [apply mix3_k1|apply mix3_stem|].
  eapply simp6_k1; [apply k1case6_val_other; [reflexivity|apply idcase6_val_other; [discriminate|]]|apply eval_k].
  apply pcase6_val_other; [intros c s' E; discriminate E|].
  apply zcase_val_other; intros b s' E; unfold Z in E; discriminate E.
Qed.

Theorem mix3_complete : forall v w, MIX3 v w -> mix3 @ v ==> w.
Proof.
  apply (MIX3_ind2 (fun v w _ => mix3 @ v ==> w) (fun g f w _ => simp6 @ mix3 @r g @r f ==> w)).
  - apply mix3_leaf.
  - apply mix3_stem.
  - apply mix3_k1.
  - intros f0 f1 y f1' y' _ H1 _ H2; apply mix3_tri, tri2_eval6; assumption.
  - intros g f g' f' w _ Hg _ Hf _ Hs; apply mix3_S; eapply simp26_eval; eassumption.
  - intros g f Hk; apply simp6_no, Hk.
  - intros a b c Ha Hab; eapply simp6_k1; [apply k1case6_val_k1, rule1_val_redex, Ha|apply k1app_eval, Hab].
  - intros b; eapply simp6_k1; [apply k1case6_val_k1, rule1_val_fix|apply eval_k].
  - intros a a' _ Ha; eapply simp6_k1;
      [apply k1case6_val_other; [reflexivity|apply idcase6_val_I]|apply recapp_eval, Ha].
  - intros c s d w Hd _ Hw; eapply simp6_k1;
      [apply k1case6_val_other; [apply pairv_not_k1|apply idcase6_val_other; [apply pairv_not_I|apply pcase6_val_pair]]
      |eapply pairapp_eval; eassumption].
  - intros b s c w Hc _ Hw; eapply simp6_k1;
      [apply k1case6_val_other; [apply pairv_not_k1|apply idcase6_val_other; [apply pairv_not_I|]]|].
    + apply pcase6_val_other; [intros c' s' E; destruct (Z_not_uncurry _ _ E)|apply zcase_val_z].
    + eapply zapp_eval; [exact Hc|]. apply mix3_S; eapply simp26_eval; [apply mix3_k1|apply mix3_pairv|exact Hw].
  - intros a f Hk Hf Hn Hz; eapply simp6_k1;
      [apply k1case6_val_other; [exact Hk|apply idcase6_val_other; [exact Hf|]]|apply eval_k].
    apply pcase6_val_other; [exact Hn|apply zcase_val_other, Hz].
Qed.

Corollary mix3_correct : forall v w, MIX3 v w -> mix3 @ v ==> w /\ same_apps v w.
Proof. intros v w H; split; [apply mix3_complete|apply mix3_ext]; exact H. Qed.
