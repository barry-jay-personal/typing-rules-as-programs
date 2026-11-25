(** * Futamura probe 1, part B: inverting mix, part 3, and soundness.

    [mix_sound]: if [mix @ v => w] then [MIX v w]; hence
    [mix_preserves_applications]: if [mix @ v => w] then for every [d]
    and [x], [v @ d => x] if and only if [w @ d => x]. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates fut_mix fut_mix_sound fut_mix_sound2.
Set Default Proof Using "Type".

Local Opaque equal get_k1 mix.

Lemma tri2_inv : forall k p1 p2 p3 f0 f1 y w ja jb jc jd, evaln ja (tri2 @ mix) p1 -> evaln jb (p1 @ f0) p2 ->
  evaln jc (p2 @ f1) p3 -> evaln jd (p3 @ y) w -> ja < k -> jb < k -> jc < k -> jd < k ->
  exists f1' y' j1 j2, evaln j1 (mix @ f1) f1' /\ evaln j2 (mix @ y) y' /\ w = 'triage[f0, f1', y'] /\ j1 < k /\ j2 < k.
Proof.
  intros k p1 p2 p3 f0 f1 y w ja jb jc jd H1 H2 H3 H4 Hk1 Hk2 Hk3 Hk4; unfold tri2 in H1.
  crunchm; finl.
Qed.

Theorem mix_sound : forall k v w, evaln k (mix @ v) w -> MIX v w.
Proof.
  induction k as [k IH] using lt_wf_ind; intros v w H.
  destruct (mix_inv_Z _ _ _ H) as [j1 [j2 [g [H1 [H2 [Hj1 Hj2]]]]]].
  destruct (mixb_inv k _ _ _ _ _ H1 H2 Hj1 Hj2)
    as [[-> ->]|[[u [-> ->]]|[[y [-> ->]]|[S|T]]]]; [constructor|constructor|constructor| |].
  - destruct S as [g0 [f0 [p1 [p2 [ja [jb [jc [-> [Ha [Hb [Hc [Hka [Hkb Hkc]]]]]]]]]]]]].
    destruct (simp2_inv k _ _ _ _ _ _ _ _ Ha Hb Hc Hka Hkb Hkc)
      as [g' [f' [q1 [q2 [i1 [i2 [i3 [i4 [i5 [G [F [Q1 [Q2 [Q3 [Hi1 [Hi2 [Hi3 [Hi4 Hi5]]]]]]]]]]]]]]]]]].
    apply M_S with g' f'; [exact (IH i1 Hi1 _ _ G)|exact (IH i2 Hi2 _ _ F)|].
    destruct (simp_inv k _ _ _ _ _ _ _ _ Q1 Q2 Q3 Hi3 Hi4 Hi5)
      as [[Hk ->]|[[a [b [c [-> [-> [Ha' [Hab ->]]]]]]]|[[b [-> [-> ->]]]|[[a [j [-> [-> [Hj Hjk]]]]]|[a [-> [Hk [HI ->]]]]]]]].
    + apply S_no, Hk.
    + apply S_redex; assumption.
    + apply S_fix.
    + apply S_eta, (IH j Hjk _ _ Hj).
    + apply S_other; assumption.
  - destruct T as [f0 [f1 [y [p1 [p2 [p3 [ja [jb [jc [jd [-> [Ha [Hb [Hc [Hd [Hka [Hkb [Hkc Hkd]]]]]]]]]]]]]]]]]].
    destruct (tri2_inv k _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hc Hd Hka Hkb Hkc Hkd)
      as [f1' [y' [i1 [i2 [F1 [Y [-> [Hi1 Hi2]]]]]]]].
    constructor; [exact (IH i1 Hi1 _ _ F1)|exact (IH i2 Hi2 _ _ Y)].
Qed.

Corollary mix_sound_eval : forall v w, mix @ v ==> w -> MIX v w.
Proof. intros v w H; destruct (eval_evaln _ _ H) as [k Hk]; exact (mix_sound k v w Hk). Qed.

(** The headline of part B. *)
Theorem mix_preserves_applications : forall v w, mix @ v ==> w -> forall d x, v @ d ==> x <-> w @ d ==> x.
Proof. intros v w H; apply mix_ext, mix_sound_eval, H. Qed.

(** [mix] computes exactly its specification. *)
Theorem mix_iff_spec : forall v w, mix @ v ==> w <-> MIX v w.
Proof. intros v w; split; [apply mix_sound_eval|apply mix_complete]. Qed.
