(** * Futamura probe 16, part B2: the light bwalk, sound with heights.

    [CWh R k]: the relation [CW] of the checked bwalk without its triage
    case, where each application computed by the static, pair and unfold
    rules is evaluated at a height of at most [k].  [opt_statrec_sound_h]: an
    evaluation of the light bwalk of height [n <= k] lies in [CWh R k]. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness functions updates fut_mix fut_mix_sound fut5_mix fut6_mix.
From BigStep Require Import fut6_sound1 fut6_sound2 fut7_opt fut9_typed.
From BigStep Require Import fut11_walk fut11_gsound fut11_twalk fut11_cwalk fut11_csound.
From BigStep Require Import fut16_lwalk fut16_hsound1.
Set Default Proof Using "Type".

Section H.
Variable R : rules.
Variable k : nat.

Inductive CWh : Combination -> Combination -> Prop :=
| CWh_keep : forall v, CWh v v
| CWh_S : forall g f g' f' w, tag_of ('S2[g,f]) = None -> CWh g g' -> CWh f f' -> CSWh g' f' w ->
    reservedb w = false -> CWh ('S2[g,f]) w
with CSWh : Combination -> Combination -> Combination -> Prop :=
| CSWh_no : forall g f, k1_of g = Lf -> CSWh g f ('S2[g,f])
| CSWh_static : forall a b c, r_static R = true -> a <> self_apply -> (exists j, j <= k /\ evaln j (a @ b) c) ->
    CSWh ('K1 a) ('K1 b) ('K1 c)
| CSWh_k1res : forall a b, r_static R = false \/ a = self_apply -> CSWh ('K1 a) ('K1 b) ('S2['K1 a, 'K1 b])
| CSWh_eta : forall a a', r_eta R = true -> CWh a a' -> CSWh ('K1 a) 'I a'
| CSWh_pair : forall c s d w, r_pair R = true -> (exists j, j <= k /\ evaln j (c @ s) d) -> CWh d w ->
    CSWh ('K1 ('S2['I,'K1 c])) (pairv s) w
| CSWh_unfold : forall b s c w, r_unfold R = true -> (exists j, j <= k /\ evaln j (b @ Z b) c) ->
    CWh ('S2['K1 c, pairv s]) w -> CSWh ('K1 (Z b)) (pairv s) w
| CSWh_other : forall a f, k1_of f = Lf -> (f = 'I -> r_eta R = false) ->
    (forall c s, a = 'S2['I,'K1 c] -> f = pairv s -> r_pair R = false) ->
    (forall b s, a = Z b -> f = pairv s -> r_unfold R = false) -> CSWh ('K1 a) f ('S2['K1 a, f]).

Scheme CWh_ind2 := Induction for CWh Sort Prop
with CSWh_ind2 := Induction for CSWh Sort Prop.

(** Forgetting the heights gives the relation of the checked bwalk. *)
Lemma CWh_CW : forall O v w, CWh v w -> CW O R v w.
Proof.
  intros O.
  apply (CWh_ind2 (fun v w _ => CW O R v w) (fun g f w _ => CSW O R g f w)); intros;
    try (econstructor; eassumption).
  - apply CSW_static; [assumption|assumption|].
    match goal with H : exists j, _ |- _ => destruct H as [j [_ Hj]]; exact (evaln_eval _ _ _ Hj) end.
  - eapply CSW_pair; [assumption| |eassumption].
    match goal with H : exists j, _ |- _ => destruct H as [j [_ Hj]]; exact (evaln_eval _ _ _ Hj) end.
  - eapply CSW_unfold; [assumption| |eassumption].
    match goal with H : exists j, _ |- _ => destruct H as [j [_ Hj]]; exact (evaln_eval _ _ _ Hj) end.
Qed.
End H.

Lemma CWh_mono : forall R k k' v w, k <= k' -> CWh R k v w -> CWh R k' v w.
Proof.
  intros R k k' v w Hle.
  apply (CWh_ind2 R k (fun v w _ => CWh R k' v w) (fun g f w _ => CSWh R k' g f w)); intros;
    try (econstructor; eassumption).
  - apply CSWh_static; [assumption|assumption|].
    match goal with H : exists j, _ |- _ => destruct H as [j [Hj1 Hj]]; exists j; split; [lia|exact Hj] end.
  - eapply CSWh_pair; [assumption| |eassumption].
    match goal with H : exists j, _ |- _ => destruct H as [j [Hj1 Hj]]; exists j; split; [lia|exact Hj] end.
  - eapply CSWh_unfold; [assumption| |eassumption].
    match goal with H : exists j, _ |- _ => destruct H as [j [Hj1 Hj]]; exists j; split; [lia|exact Hj] end.
Qed.

(** ** Inversion of the light bwalk *)

Local Opaque equal get_k1 read_Z rc rs shape_chk zshape_chk pair_comb get_tagged resv.
Local Opaque zR pR iR kR simpR simp2R tri2 mixbR scR tcO chkT infer statrec_body.

Lemma opt_statrec_inv_Z : forall R k v w, evaln k (opt_statrec R @ v) w ->
  exists j1 j2 g, evaln j1 (statrec_body R @ opt_statrec R) g /\ evaln j2 (g @ v) w /\ j1 < k /\ j2 < k.
Proof.
  intros R k v w H; unfold opt_statrec, Z, self_apply, wait1 in *; crunchn; finl.
Qed.

Local Transparent statrec_body.
Local Opaque opt_statrec.

Lemma statrec_body_inv : forall R k j1 j2 g v w, evaln j1 (statrec_body R @ opt_statrec R) g -> evaln j2 (g @ v) w -> j1 < k -> j2 < k ->
  w = v \/
  (exists g0 f0 p1 p2 ja jb jc, v = 'S2[g0,f0] /\ tag_of v = None /\ evaln ja (scR R @ opt_statrec R) p1 /\
     evaln jb (p1 @ g0) p2 /\ evaln jc (p2 @ f0) w /\ ja < k /\ jb < k /\ jc < k).
Proof.
  intros R k j1 j2 g v w H1 H2 Hk1 Hk2; unfold statrec_body, cwbN, tkeep in H1.
  pose proof (get_tagged_spec v) as HG.
  destruct (tag_of v) as [[c n]|] eqn:E.
  - apply tag_of_some in E; subst v. crunchm; finl.
  - destruct v as [|u|[|g0|f0 f1] y]; crunchm; finl.
Qed.

Local Opaque statrec_body.

Theorem opt_statrec_sound_h : forall R n k v w, n <= k -> evaln n (opt_statrec R @ v) w -> CWh R k v w.
Proof.
  intros R; induction n as [n IH] using lt_wf_ind; intros k v w Hnk H.
  destruct (opt_statrec_inv_Z _ _ _ _ H) as [j1 [j2 [g [H1 [H2 [Hj1 Hj2]]]]]].
  destruct (statrec_body_inv R n _ _ _ _ _ H1 H2 Hj1 Hj2) as [->|S]; [apply CWh_keep|].
  destruct S as [g0 [f0 [p1 [p2 [ja [jb [jc [-> [Et [Ha [Hb [Hc [Hka [Hkb Hkc]]]]]]]]]]]]]].
  destruct (sc_inv R _ n _ _ _ _ _ _ _ _ Ha Hb Hc Hka Hkb Hkc)
    as [q1 [q2 [w0 [i1 [i2 [i3 [Q1 [Q2 [Q3 [Hi1 [Hi2 [Hi3 Hor]]]]]]]]]]]].
  destruct Hor as [[Hr ->]| ->]; [|apply CWh_keep].
  destruct (simp2R_inv_g R _ n _ _ _ _ _ _ _ _ Q1 Q2 Q3 Hi1 Hi2 Hi3)
    as [g' [f' [r1 [r2 [l1 [l2 [l3 [l4 [l5 [G [F [R1 [R2 [R3 [Hl1 [Hl2 [Hl3 [Hl4 Hl5]]]]]]]]]]]]]]]]]].
  apply CWh_S with g' f'; [exact Et|exact (IH l1 Hl1 k _ _ ltac:(lia) G)|exact (IH l2 Hl2 k _ _ ltac:(lia) F)| |exact Hr].
  destruct (simpR_inv_h R _ n _ _ _ _ _ _ _ _ R1 R2 R3 Hl3 Hl4 Hl5)
    as [[Hk ->]|[[a [b [c [-> [-> [Es [Ha' [[jh [Hjh Hjhk]] ->]]]]]]]]|[[a [b [-> [-> [Hr' ->]]]]]|[[a [j [-> [-> [Ee [Hj Hjk]]]]]]|
       [[c [s [d [j [-> [-> [Ep [[jh [Hjh Hjhk]] [Hj Hjk]]]]]]]]]|[[b [s [c [j [-> [-> [Eu [[jh [Hjh Hjhk]] [Hj Hjk]]]]]]]]]|
       [a [-> [Hk [HI [Ea [Ez ->]]]]]]]]]]]].
  - apply CSWh_no, Hk.
  - apply CSWh_static; [assumption|assumption|exists jh; split; [lia|exact Hjh]].
  - apply CSWh_k1res, Hr'.
  - apply CSWh_eta; [exact Ee|exact (IH j Hjk k _ _ ltac:(lia) Hj)].
  - eapply CSWh_pair; [exact Ep|exists jh; split; [lia|exact Hjh]|exact (IH j Hjk k _ _ ltac:(lia) Hj)].
  - eapply CSWh_unfold; [exact Eu|exists jh; split; [lia|exact Hjh]|exact (IH j Hjk k _ _ ltac:(lia) Hj)].
  - apply CSWh_other; assumption.
Qed.

Corollary opt_statrec_sound_eval : forall O R v w, opt_statrec R @ v ==> w -> CW O R v w.
Proof.
  intros O R v w H; destruct (eval_evaln _ _ H) as [n Hn]; exact (CWh_CW R n O v w (opt_statrec_sound_h R n n v w (le_n n) Hn)).
Qed.

Theorem opt_statrec_optimiser : forall R, optimiser (opt_statrec R).
Proof. intros R p q u v H; exact (cw_ext Lf R p q (opt_statrec_sound_eval Lf R p q H) u v). Qed.

Theorem opt_statrec_sound_optimiser : forall O R, ontology_sound O -> typed_optimiser O (opt_statrec R).
Proof.
  intros O R HO; split; [apply opt_statrec_optimiser|].
  intros p q H; exact (proj2 (cw_app_typed_rewrite O R HO p q (opt_statrec_sound_eval O R p q H))).
Qed.
