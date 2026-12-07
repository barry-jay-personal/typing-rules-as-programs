(** * Futamura probe 1, part B: inverting mix, part 1 (fixfunction, bwalk, children).

    Together with fut_mix_sound2.v and fut_mix_sound3.v this proves
    [mix_sound]: if [mix @ v => w] then [MIX v w].  The proof inverts the
    evaluation of [mix], by induction on its height ([evaln]). *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates fut_mix.
Set Default Proof Using "Type".

Local Opaque equal get_k1.

Ltac crunchm := do 40 (try (inv_evaln; add_evals; dedup)).

Lemma evaln_app2 : forall j1 j2 f x y a w, evaln j1 (f @ x) a -> evaln j2 (a @ y) w ->
  evaln (S (Nat.max j1 j2)) (f @ x @r y) w.
Proof.
  intros; eapply evaln_appl; eapply evaln_mono; try eassumption; lia.
Qed.

Local Opaque mixb.

Lemma mix_inv_Z : forall k v w, evaln k (mix @ v) w ->
  exists j1 j2 g, evaln j1 (mixb @ mix) g /\ evaln j2 (g @ v) w /\ j1 < k /\ j2 < k.
Proof.
  intros k v w H; unfold mix, Z, self_apply, wait1 in *; crunchn; finl.
Qed.

Local Transparent mixb.
Local Opaque mix simp2 tri2.

Lemma mixb_inv : forall k j1 j2 g v w, evaln j1 (mixb @ mix) g -> evaln j2 (g @ v) w -> j1 < k -> j2 < k ->
  (v = Lf /\ w = Lf) \/ (exists u, v = Sm u /\ w = Sm u) \/ (exists y, v = 'K1 y /\ w = 'K1 y) \/
  (exists g0 f0 p1 p2 ja jb jc, v = 'S2[g0,f0] /\ evaln ja (simp2 @ mix) p1 /\ evaln jb (p1 @ g0) p2 /\
     evaln jc (p2 @ f0) w /\ ja < k /\ jb < k /\ jc < k) \/
  (exists f0 f1 y p1 p2 p3 ja jb jc jd, v = 'triage[f0,f1,y] /\ evaln ja (tri2 @ mix) p1 /\ evaln jb (p1 @ f0) p2 /\
     evaln jc (p2 @ f1) p3 /\ evaln jd (p3 @ y) w /\ ja < k /\ jb < k /\ jc < k /\ jd < k).
Proof.
  intros k j1 j2 g v w H1 H2 Hk1 Hk2; unfold mixb in H1.
  destruct v as [|u|[|g0|f0 f1] y]; crunchm; finl.
Qed.

Local Transparent simp2.
Local Opaque simp.

Lemma simp2_inv : forall k p1 p2 g f w ja jb jc, evaln ja (simp2 @ mix) p1 -> evaln jb (p1 @ g) p2 -> evaln jc (p2 @ f) w ->
  ja < k -> jb < k -> jc < k ->
  exists g' f' q1 q2 j1 j2 j3 j4 j5, evaln j1 (mix @ g) g' /\ evaln j2 (mix @ f) f' /\
    evaln j3 (simp @ mix) q1 /\ evaln j4 (q1 @ g') q2 /\ evaln j5 (q2 @ f') w /\
    j1 < k /\ j2 < k /\ j3 < k /\ j4 < k /\ j5 < k.
Proof.
  intros k p1 p2 g f w ja jb jc H1 H2 H3 Hk1 Hk2 Hk3; unfold simp2 in H1.
  crunchm; finl.
Qed.

