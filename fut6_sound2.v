(** * Futamura probe 6, part B2: soundness of mix3 (simplification step and induction).

    [mix3_sound]: if [mix3 @ v => w] then [MIX3 v w].  The proof follows
    fut_mix_sound*.v: induction on the height of the evaluation
    ([evaln]); the partial applications of [k1case6] are identified by
    determinism with the forward lemmas of fut6_mix.v, so that only the
    small delayed trees ([recapp], [pairapp], [zapp]) are inverted. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness functions updates fut_mix fut_mix_sound fut5_mix.
From BigStep Require Import fut6_mix fut6_sound1.
Set Default Proof Using "Type".

Local Opaque equal get_k1 read_Z rc rs shape_chk zshape_chk pair_comb mixb3 mix3 simp26 tri2.

Local Opaque tri2.
Local Transparent simp6.
Local Opaque k1case6.

Ltac splitev H := repeat match goal with H : eval (Fk (Fk ?a ?b) (Sm ?c)) ?v |- _ =>
  let w := fresh "w" in let H1 := fresh "Hs" in let H2 := fresh "Hs" in
  destruct (appl_inv _ _ _ _ H) as [w [H1 H2]]; clear H end.

Lemma not_af : forall a f, matchb pat_af (Fk a f) = false -> forall c s, a = 'S2['I,'K1 c] -> f <> pairv s.
Proof.
  intros a f E c s -> ->.
  assert (matchb pat_af (Fk ('S2['I,'K1 c]) (pairv s)) = true) by (apply pat_af_iff; eauto). congruence.
Qed.

Lemma not_zf : forall a f, matchb pat_zf (Fk a f) = false -> forall b s, a = Z b -> f <> pairv s.
Proof.
  intros a f E b s -> ->.
  assert (matchb pat_zf (Fk (Z b) (pairv s)) = true) by (apply pat_zf_iff; eauto). congruence.
Qed.

Lemma simp6_inv : forall k q1 q2 g f w ja jb jc, evaln ja (simp6 @ mix3) q1 -> evaln jb (q1 @ g) q2 -> evaln jc (q2 @ f) w ->
  ja < k -> jb < k -> jc < k ->
  (k1_of g = Lf /\ w = 'S2[g,f]) \/
  (exists a b c, g = 'K1 a /\ f = 'K1 b /\ a <> self_apply /\ a @ b ==> c /\ w = 'K1 c) \/
  (exists b, g = 'K1 self_apply /\ f = 'K1 b /\ w = 'S2['K1 self_apply, 'K1 b]) \/
  (exists a j, g = 'K1 a /\ f = 'I /\ evaln j (mix3 @ a) w /\ j < k) \/
  (exists c s d j, g = 'K1 ('S2['I,'K1 c]) /\ f = pairv s /\ c @ s ==> d /\ evaln j (mix3 @ d) w /\ j < k) \/
  (exists b s c j, g = 'K1 (Z b) /\ f = pairv s /\ b @ Z b ==> c /\
     evaln j (mix3 @ 'S2['K1 c, pairv s]) w /\ j < k) \/
  (exists a, g = 'K1 a /\ k1_of f = Lf /\ f <> 'I /\ matchb pat_af (Fk a f) = false /\
     matchb pat_zf (Fk a f) = false /\ w = 'S2['K1 a, f]).
Proof.
  intros k q1 q2 g f w ja jb jc H1 H2 H3 Hk1 Hk2 Hk3; unfold simp6 in H1.
  pose proof (get_k1_spec g) as Hg.
  destruct (k1case6_partial mix3) as [p0 Hp0].
  destruct g as [|u|[|a|x1 x2] y]; cbn [k1_of] in Hg.
  1,2,4,5: left; split; [reflexivity|]; crunchm; reflexivity.
  right.
  destruct (combination_eq_dec f 'I) as [->|EI].
  - pose proof (k1case6_val_other mix3 y 'I _ eq_refl (idcase6_val_I mix3 y)) as HK. splitev HK.
    crunchm. unfold recapp in *. crunchm.
    right; right; left; do 2 eexists; split; [reflexivity|split; [reflexivity|split; [eassumption|lia]]].
  - destruct (k1_of f) eqn:Ef.
    + destruct (matchb pat_af (Fk y f)) eqn:Ea.
      * apply pat_af_iff in Ea as [c [s [-> ->]]].
        pose proof (k1case6_val_other mix3 _ _ _ Ef
          (idcase6_val_other mix3 _ _ _ EI (pcase6_val_pair mix3 c s))) as HK. splitev HK.
        crunchm. unfold pairapp in *. crunchm.
        right; right; right; left; do 4 eexists; split; [reflexivity|split; [reflexivity|split; [eassumption|split; [eassumption|lia]]]].
      * destruct (matchb pat_zf (Fk y f)) eqn:Ez.
        -- apply pat_zf_iff in Ez as [b [s [-> ->]]].
           pose proof (read_Z_eval (Z b)) as Hr; rewrite read_Z_Z in Hr.
           pose proof (k1case6_val_other mix3 _ _ _ Ef
             (idcase6_val_other mix3 _ _ _ EI (pcase6_val_other mix3 _ _ _ (not_af _ _ Ea) (zcase_val_z mix3 b s)))) as HK.
           splitev HK. crunchm. unfold zapp in *. crunchm.
           right; right; right; right; left; do 4 eexists; split; [reflexivity|split; [reflexivity|split; [eassumption|split; [eassumption|lia]]]].
        -- pose proof (k1case6_val_other mix3 _ _ _ Ef
             (idcase6_val_other mix3 _ _ _ EI (pcase6_val_other mix3 _ _ _ (not_af _ _ Ea) (zcase_val_other mix3 _ _ (not_zf _ _ Ez))))) as HK.
           splitev HK. crunchm.
           right; right; right; right; right; eexists; repeat split; assumption.
    + destruct f as [|fu|[|x|x1 x2] b]; cbn in Ef; try discriminate. injection Ef as <-.
      destruct (combination_eq_dec y self_apply) as [->|E].
      * pose proof (k1case6_val_k1 mix3 self_apply b _ (rule1_val_fix b ('K1 b))) as HK. splitev HK.
        crunchm. right; left; eexists; split; [reflexivity|split; reflexivity].
      * pose proof (k1case6_val_k1 mix3 y b _ (rule1_val_redex y b ('K1 b) E)) as HK. splitev HK.
        crunchm. unfold k1app in *. crunchm.
        left; do 3 eexists; split; [reflexivity|split; [reflexivity|split; [exact E|split; [eassumption|reflexivity]]]].
    + destruct f as [|fu|[|x|x1 x2] b]; cbn in Ef; discriminate.
Qed.

(** [MIX3] on [S2[K1 c, pairv s]] can only go through [SIMP3 (K1 c) (pairv s)]. *)
Lemma MIX3_pairv_inv : forall s f', MIX3 (pairv s) f' -> f' = pairv s.
Proof.
  intros s f' H; unfold pairv in H. inversion H; subst.
  match goal with H : MIX3 ('K1 _) _ |- _ => inversion H; subst end.
  match goal with H : MIX3 'K _ |- _ => inversion H; subst end.
  match goal with H : SIMP3 _ _ _ |- _ => inversion H; subst end; try discriminate; try reflexivity;
  match goal with H : _ = pairv _ |- _ => discriminate H | H : 'K = 'I |- _ => discriminate H end.
Qed.

Lemma MIX3_K1_pairv_inv : forall c s w, MIX3 ('S2['K1 c, pairv s]) w -> SIMP3 ('K1 c) (pairv s) w.
Proof.
  intros c s w H; inversion H; subst.
  match goal with H : MIX3 ('K1 _) _ |- _ => inversion H; subst end.
  match goal with H : MIX3 (pairv _) _ |- _ => apply MIX3_pairv_inv in H; subst end.
  assumption.
Qed.

Theorem mix3_sound : forall k v w, evaln k (mix3 @ v) w -> MIX3 v w.
Proof.
  induction k as [k IH] using lt_wf_ind; intros v w H.
  destruct (mix3_inv_Z _ _ _ H) as [j1 [j2 [g [H1 [H2 [Hj1 Hj2]]]]]].
  destruct (mixb3_inv k _ _ _ _ _ H1 H2 Hj1 Hj2)
    as [[-> ->]|[[u [-> ->]]|[[y [-> ->]]|[S|T]]]]; [constructor|constructor|constructor| |].
  - destruct S as [g0 [f0 [p1 [p2 [ja [jb [jc [-> [Ha [Hb [Hc [Hka [Hkb Hkc]]]]]]]]]]]]].
    destruct (simp26_inv k _ _ _ _ _ _ _ _ Ha Hb Hc Hka Hkb Hkc)
      as [g' [f' [q1 [q2 [i1 [i2 [i3 [i4 [i5 [G [F [Q1 [Q2 [Q3 [Hi1 [Hi2 [Hi3 [Hi4 Hi5]]]]]]]]]]]]]]]]]].
    apply M3_S with g' f'; [exact (IH i1 Hi1 _ _ G)|exact (IH i2 Hi2 _ _ F)|].
    destruct (simp6_inv k _ _ _ _ _ _ _ _ Q1 Q2 Q3 Hi3 Hi4 Hi5)
      as [[Hk ->]|[[a [b [c [-> [-> [Ha' [Hab ->]]]]]]]|[[b [-> [-> ->]]]|[[a [j [-> [-> [Hj Hjk]]]]]|
         [[c [s [d [j [-> [-> [Hd [Hj Hjk]]]]]]]]|[[b [s [c [j [-> [-> [Hc' [Hj Hjk]]]]]]]]|
         [a [-> [Hk [HI [Ea [Ez ->]]]]]]]]]]]].
    + apply S3_no, Hk.
    + apply S3_redex; assumption.
    + apply S3_fix.
    + apply S3_eta, (IH j Hjk _ _ Hj).
    + eapply S3_pair; [exact Hd|exact (IH j Hjk _ _ Hj)].
    + eapply S3_zpair; [exact Hc'|]. apply MIX3_K1_pairv_inv, (IH j Hjk _ _ Hj).
    + apply S3_other; [exact Hk|exact HI|apply not_af, Ea|apply not_zf, Ez].
  - destruct T as [f0 [f1 [y [p1 [p2 [p3 [ja [jb [jc [jd [-> [Ha [Hb [Hc [Hd [Hka [Hkb [Hkc Hkd]]]]]]]]]]]]]]]]]].
    destruct (tri2_inv6 k _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hc Hd Hka Hkb Hkc Hkd)
      as [f1' [y' [i1 [i2 [F1 [Y [-> [Hi1 Hi2]]]]]]]].
    constructor; [exact (IH i1 Hi1 _ _ F1)|exact (IH i2 Hi2 _ _ Y)].
Qed.

Corollary mix3_sound_eval : forall v w, mix3 @ v ==> w -> MIX3 v w.
Proof. intros v w H; destruct (eval_evaln _ _ H) as [k Hk]; exact (mix3_sound k v w Hk). Qed.

Theorem mix3_iff_spec : forall v w, mix3 @ v ==> w <-> MIX3 v w.
Proof. intros v w; split; [apply mix3_sound_eval|apply mix3_complete]. Qed.

Theorem mix3_preserves_applications : forall v w, mix3 @ v ==> w -> same_apps v w.
Proof. intros v w H; apply mix3_ext, mix3_sound_eval, H. Qed.
