(** * Futamura probe 11, part J3: soundness of the checked bwalk.

    [cwalk_sound]: if [cwalk O R @ v ==> w] then [CW O R v w].  As for
    [branch_statrec_sound], by induction on the height of the evaluation, reusing
    the generic inversion lemmas of fut11_gsound.v. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness functions updates fut_mix fut_mix_sound fut5_mix fut6_mix.
From BigStep Require Import fut6_sound1 fut6_sound2 fut7_opt.
From BigStep Require Import fut11_walk fut11_gsound fut11_cwalk.
Set Default Proof Using "Type".

Local Opaque equal get_k1 read_Z rc rs shape_chk zshape_chk pair_comb get_tagged resv.
Local Opaque zR pR iR kR simpR simp2R tri2 mixbR scR tcO infer.

Lemma chkT_spec : forall r, chkT @ r ==> (if okT r then 'K else 'KI).
Proof.
  intros r; unfold chkT.
  destruct r as [|T|a b]; cbn [okT]; [ev2| |ev2].
  destruct T as [|u|X1 X2]; [ev2|ev2|].
  destruct (resv_spec X1) as [q [Hq Hiff]].
  destruct (reservedb X1) eqn:E; cbn [negb].
  - destruct q as [|q|q1 q2]; [discriminate (proj1 Hiff eq_refl)|ev2|ev2].
  - rewrite (proj2 Hiff eq_refl) in Hq; ev2.
Qed.
Local Opaque chkT.

Local Opaque cwb.

Lemma cwalk_inv_Z : forall O R k v w, evaln k (cwalk O R @ v) w ->
  exists j1 j2 g, evaln j1 (cwb O R @ cwalk O R) g /\ evaln j2 (g @ v) w /\ j1 < k /\ j2 < k.
Proof.
  intros O R k v w H; unfold cwalk, Z, self_apply, wait1 in *; crunchn; finl.
Qed.

Local Transparent cwb.
Local Opaque cwalk.

Lemma cwb_inv : forall O R k j1 j2 g v w, evaln j1 (cwb O R @ cwalk O R) g -> evaln j2 (g @ v) w -> j1 < k -> j2 < k ->
  w = v \/
  (exists g0 f0 p1 p2 ja jb jc, v = 'S2[g0,f0] /\ tag_of v = None /\ evaln ja (scR R @ cwalk O R) p1 /\
     evaln jb (p1 @ g0) p2 /\ evaln jc (p2 @ f0) w /\ ja < k /\ jb < k /\ jc < k) \/
  (exists f0 f1 y p1 p2 p3 ja jb jc jd, v = 'triage[f0,f1,y] /\ evaln ja (tcO O @ cwalk O R) p1 /\
     evaln jb (p1 @ f0) p2 /\ evaln jc (p2 @ f1) p3 /\ evaln jd (p3 @ y) w /\ ja < k /\ jb < k /\ jc < k /\ jd < k).
Proof.
  intros O R k j1 j2 g v w H1 H2 Hk1 Hk2; unfold cwb, cwbN in H1.
  pose proof (get_tagged_spec v) as HG.
  destruct (tag_of v) as [[c n]|] eqn:E.
  - apply tag_of_some in E; subst v. crunchm; finl.
  - destruct v as [|u|[|g0|f0 f1] y]; crunchm; finl.
Qed.

Local Opaque cwb.

Lemma resv_Lf : forall X, resv @ X ==> Lf -> reservedb X = false.
Proof.
  intros X H; destruct (resv_spec X) as [r [Hr Hiff]].
  pose proof (eval_deterministic _ _ H _ Hr) as <-. apply Hiff; reflexivity.
Qed.

Local Transparent scR.

Lemma sc_inv : forall R rec k p1 p2 g f w ja jb jc, evaln ja (scR R @ rec) p1 -> evaln jb (p1 @ g) p2 ->
  evaln jc (p2 @ f) w -> ja < k -> jb < k -> jc < k ->
  exists q1 q2 w0 j1 j2 j3, evaln j1 (simp2R R @ rec) q1 /\ evaln j2 (q1 @ g) q2 /\ evaln j3 (q2 @ f) w0 /\
    j1 < k /\ j2 < k /\ j3 < k /\ ((reservedb w0 = false /\ w = w0) \/ w = 'S2[g,f]).
Proof.
  intros R rec k p1 p2 g f w ja jb jc H1 H2 H3 Hk1 Hk2 Hk3; unfold scR, scN in H1.
  crunchm.
  all: do 6 eexists; split; [eassumption|split; [eassumption|split; [eassumption|split; [lia|split; [lia|split; [lia|]]]]]].
  all: first [right; reflexivity
             | left; split; [|reflexivity];
               match goal with Hr : evaln _ (resv @ ?X) Lf |- _ => exact (resv_Lf X (evaln_eval _ _ _ Hr)) end].
Qed.

Local Opaque scR.
Local Transparent tcO.

Lemma tc_inv : forall O rec k p1 p2 p3 f0 f1 y w ja jb jc jd, evaln ja (tcO O @ rec) p1 -> evaln jb (p1 @ f0) p2 ->
  evaln jc (p2 @ f1) p3 -> evaln jd (p3 @ y) w -> ja < k -> jb < k -> jc < k -> jd < k ->
  exists q1 q2 q3 t j1 j2 j3 j4, evaln j1 (tri2 @ rec) q1 /\ evaln j2 (q1 @ f0) q2 /\ evaln j3 (q2 @ f1) q3 /\
    evaln j4 (q3 @ y) t /\ j1 < k /\ j2 < k /\ j3 < k /\ j4 < k /\
    ((exists r, infer O @ t ==> r /\ okT r = true /\ w = t) \/ w = 'triage[f0,f1,y]).
Proof.
  intros O rec k p1 p2 p3 f0 f1 y w ja jb jc jd H1 H2 H3 H4 Hk1 Hk2 Hk3 Hk4; unfold tcO, tcN in H1.
  crunchm.
  match goal with Hc : chkT @ ?r ==> ?b |- _ =>
    pose proof (eval_deterministic _ _ Hc _ (chkT_spec r)) as Eb; subst b; destruct (okT r) eqn:Eo end.
  all: crunchm.
  all: do 8 eexists; split; [eassumption|split; [eassumption|split; [eassumption|split; [eassumption|]]]].
  all: split; [lia|split; [lia|split; [lia|split; [lia|]]]].
  all: first [right; reflexivity | left; eexists; split; [eassumption|split; [exact Eo|reflexivity]]].
Qed.
