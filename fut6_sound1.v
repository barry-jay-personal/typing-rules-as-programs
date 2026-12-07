(** * Futamura probe 6, part B1: soundness of mix3 (fixfunction, bwalk, children).

    [mix3_sound]: if [mix3 @ v => w] then [MIX3 v w].  The proof follows
    fut_mix_sound*.v: induction on the height of the evaluation
    ([evaln]); the partial applications of [k1case6] are identified by
    determinism with the forward lemmas of fut6_mix.v, so that only the
    small delayed trees ([recapp], [pairapp], [zapp]) are inverted. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness functions updates fut_mix fut_mix_sound fut5_mix.
From BigStep Require Import fut6_mix.
Set Default Proof Using "Type".

Local Opaque equal get_k1 read_Z rc rs shape_chk zshape_chk pair_comb.

Local Opaque mixb3.

Lemma mix3_inv_Z : forall k v w, evaln k (mix3 @ v) w ->
  exists j1 j2 g, evaln j1 (mixb3 @ mix3) g /\ evaln j2 (g @ v) w /\ j1 < k /\ j2 < k.
Proof.
  intros k v w H; unfold mix3, Z, self_apply, wait1 in *; crunchn; finl.
Qed.

Local Transparent mixb3.
Local Opaque mix3 simp26 tri2.

Lemma mixb3_inv : forall k j1 j2 g v w, evaln j1 (mixb3 @ mix3) g -> evaln j2 (g @ v) w -> j1 < k -> j2 < k ->
  (v = Lf /\ w = Lf) \/ (exists u, v = Sm u /\ w = Sm u) \/ (exists y, v = 'K1 y /\ w = 'K1 y) \/
  (exists g0 f0 p1 p2 ja jb jc, v = 'S2[g0,f0] /\ evaln ja (simp26 @ mix3) p1 /\ evaln jb (p1 @ g0) p2 /\
     evaln jc (p2 @ f0) w /\ ja < k /\ jb < k /\ jc < k) \/
  (exists f0 f1 y p1 p2 p3 ja jb jc jd, v = 'triage[f0,f1,y] /\ evaln ja (tri2 @ mix3) p1 /\ evaln jb (p1 @ f0) p2 /\
     evaln jc (p2 @ f1) p3 /\ evaln jd (p3 @ y) w /\ ja < k /\ jb < k /\ jc < k /\ jd < k).
Proof.
  intros k j1 j2 g v w H1 H2 Hk1 Hk2; unfold mixb3 in H1.
  destruct v as [|u|[|g0|f0 f1] y]; crunchm; finl.
Qed.

Local Transparent simp26.
Local Opaque simp6.

Lemma simp26_inv : forall k p1 p2 g f w ja jb jc, evaln ja (simp26 @ mix3) p1 -> evaln jb (p1 @ g) p2 -> evaln jc (p2 @ f) w ->
  ja < k -> jb < k -> jc < k ->
  exists g' f' q1 q2 j1 j2 j3 j4 j5, evaln j1 (mix3 @ g) g' /\ evaln j2 (mix3 @ f) f' /\
    evaln j3 (simp6 @ mix3) q1 /\ evaln j4 (q1 @ g') q2 /\ evaln j5 (q2 @ f') w /\
    j1 < k /\ j2 < k /\ j3 < k /\ j4 < k /\ j5 < k.
Proof.
  intros k p1 p2 g f w ja jb jc H1 H2 H3 Hk1 Hk2 Hk3; unfold simp26 in H1.
  crunchm; finl.
Qed.

Local Transparent tri2.

Lemma tri2_inv6 : forall k p1 p2 p3 f0 f1 y w ja jb jc jd, evaln ja (tri2 @ mix3) p1 -> evaln jb (p1 @ f0) p2 ->
  evaln jc (p2 @ f1) p3 -> evaln jd (p3 @ y) w -> ja < k -> jb < k -> jc < k -> jd < k ->
  exists f1' y' j1 j2, evaln j1 (mix3 @ f1) f1' /\ evaln j2 (mix3 @ y) y' /\ w = 'triage[f0, f1', y'] /\ j1 < k /\ j2 < k.
Proof.
  intros k p1 p2 p3 f0 f1 y w ja jb jc jd H1 H2 H3 H4 Hk1 Hk2 Hk3 Hk4; unfold tri2 in H1.
  crunchm; finl.
Qed.

