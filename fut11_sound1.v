(** * Futamura probe 11, part B1: soundness of the bwalk (fixfunction, bwalk, children).

    [branch_statrec_sound]: if [branch_statrec R @ v => w] then [WALK R v w].  The proof is
    fut6_sound1/2.v with each rule guarded by its flag: induction on the
    height of the evaluation; the delayed value of [kR R] is identified
    by determinism with the forward lemmas of fut11_walk.v. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness functions updates fut_mix fut_mix_sound fut5_mix fut6_mix.
From BigStep Require Import fut6_sound1 fut6_sound2 fut7_opt.
From BigStep Require Import fut11_walk.
Set Default Proof Using "Type".

Local Opaque equal get_k1 read_Z rc rs shape_chk zshape_chk pair_comb.
Local Opaque zR pR iR kR simpR simp2R tri2 mixbR.

Lemma branch_statrec_inv_Z : forall R k v w, evaln k (branch_statrec R @ v) w ->
  exists j1 j2 g, evaln j1 (mixbR R @ branch_statrec R) g /\ evaln j2 (g @ v) w /\ j1 < k /\ j2 < k.
Proof.
  intros R k v w H; unfold branch_statrec, Z, self_apply, wait1 in *; crunchn; finl.
Qed.

Local Opaque branch_statrec.
Local Transparent mixbR.

Lemma mixbR_inv : forall R k j1 j2 g v w, evaln j1 (mixbR R @ branch_statrec R) g -> evaln j2 (g @ v) w -> j1 < k -> j2 < k ->
  (v = Lf /\ w = Lf) \/ (exists u, v = Sm u /\ w = Sm u) \/ (exists y, v = 'K1 y /\ w = 'K1 y) \/
  (exists g0 f0 p1 p2 ja jb jc, v = 'S2[g0,f0] /\ evaln ja (simp2R R @ branch_statrec R) p1 /\ evaln jb (p1 @ g0) p2 /\
     evaln jc (p2 @ f0) w /\ ja < k /\ jb < k /\ jc < k) \/
  (exists f0 f1 y p1 p2 p3 ja jb jc jd, v = 'triage[f0,f1,y] /\ evaln ja (tri2 @ branch_statrec R) p1 /\ evaln jb (p1 @ f0) p2 /\
     evaln jc (p2 @ f1) p3 /\ evaln jd (p3 @ y) w /\ ja < k /\ jb < k /\ jc < k /\ jd < k).
Proof.
  intros R k j1 j2 g v w H1 H2 Hk1 Hk2; unfold mixbR, mixbN in H1.
  destruct v as [|u|[|g0|f0 f1] y]; crunchm; finl.
Qed.

Local Opaque mixbR.
Local Transparent simp2R.

Lemma simp2R_inv : forall R k p1 p2 g f w ja jb jc, evaln ja (simp2R R @ branch_statrec R) p1 -> evaln jb (p1 @ g) p2 ->
  evaln jc (p2 @ f) w -> ja < k -> jb < k -> jc < k ->
  exists g' f' q1 q2 j1 j2 j3 j4 j5, evaln j1 (branch_statrec R @ g) g' /\ evaln j2 (branch_statrec R @ f) f' /\
    evaln j3 (simpR R @ branch_statrec R) q1 /\ evaln j4 (q1 @ g') q2 /\ evaln j5 (q2 @ f') w /\
    j1 < k /\ j2 < k /\ j3 < k /\ j4 < k /\ j5 < k.
Proof.
  intros R k p1 p2 g f w ja jb jc H1 H2 H3 Hk1 Hk2 Hk3.
  unfold simp2R, simp2N in H1. crunchm; finl.
Qed.

Local Opaque simp2R.
Local Transparent tri2.

Lemma tri2_invR : forall R k p1 p2 p3 f0 f1 y w ja jb jc jd, evaln ja (tri2 @ branch_statrec R) p1 -> evaln jb (p1 @ f0) p2 ->
  evaln jc (p2 @ f1) p3 -> evaln jd (p3 @ y) w -> ja < k -> jb < k -> jc < k -> jd < k ->
  exists f1' y' j1 j2, evaln j1 (branch_statrec R @ f1) f1' /\ evaln j2 (branch_statrec R @ y) y' /\ w = 'triage[f0, f1', y'] /\ j1 < k /\ j2 < k.
Proof.
  intros R k p1 p2 p3 f0 f1 y w ja jb jc jd H1 H2 H3 H4 Hk1 Hk2 Hk3 Hk4.
  unfold tri2 in H1. crunchm; finl.
Qed.

Local Opaque tri2.
Local Transparent simpR.

