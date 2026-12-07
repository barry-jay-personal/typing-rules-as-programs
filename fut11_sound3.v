(** * Futamura probe 11, part B3: soundness of the bwalk (induction).

    [branch_statrec_sound]: if [branch_statrec R @ v => w] then [WALK R v w].  The proof is
    fut6_sound1/2.v with each rule guarded by its flag: induction on the
    height of the evaluation; the delayed value of [kR R] is identified
    by determinism with the forward lemmas of fut11_walk.v. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness functions updates fut_mix fut_mix_sound fut5_mix fut6_mix.
From BigStep Require Import fut6_sound1 fut6_sound2 fut7_opt.
From BigStep Require Import fut11_walk fut11_sound1 fut11_sound2.
Set Default Proof Using "Type".

Local Opaque equal get_k1 read_Z rc rs shape_chk zshape_chk pair_comb.
Local Opaque zR pR iR kR simpR simp2R tri2 mixbR.

(** [WALK] on [S2[K1 c, pairv s]] can only go through [SIMPW (K1 c) (pairv s)]. *)
Lemma WALK_pairv_inv : forall R s f', WALK R (pairv s) f' -> f' = pairv s.
Proof.
  intros R s f' H; unfold pairv in H. inversion H; subst.
  match goal with H : WALK _ ('K1 _) _ |- _ => inversion H; subst end.
  match goal with H : WALK _ 'K _ |- _ => inversion H; subst end.
  match goal with H : SIMPW _ _ _ _ |- _ => inversion H; subst end; try discriminate; try reflexivity;
  match goal with H : _ = pairv _ |- _ => discriminate H | H : 'K = 'I |- _ => discriminate H end.
Qed.

Lemma WALK_K1_pairv_inv : forall R c s w, WALK R ('S2['K1 c, pairv s]) w -> SIMPW R ('K1 c) (pairv s) w.
Proof.
  intros R c s w H; inversion H; subst.
  match goal with H : WALK _ ('K1 _) _ |- _ => inversion H; subst end.
  match goal with H : WALK _ (pairv _) _ |- _ => apply WALK_pairv_inv in H; subst end.
  assumption.
Qed.

Theorem branch_statrec_sound : forall R k v w, evaln k (branch_statrec R @ v) w -> WALK R v w.
Proof.
  intros R; induction k as [k IH] using lt_wf_ind; intros v w H.
  destruct (branch_statrec_inv_Z _ _ _ _ H) as [j1 [j2 [g [H1 [H2 [Hj1 Hj2]]]]]].
  destruct (mixbR_inv R k _ _ _ _ _ H1 H2 Hj1 Hj2)
    as [[-> ->]|[[u [-> ->]]|[[y [-> ->]]|[S|T]]]]; [constructor|constructor|constructor| |].
  - destruct S as [g0 [f0 [p1 [p2 [ja [jb [jc [-> [Ha [Hb [Hc [Hka [Hkb Hkc]]]]]]]]]]]]].
    destruct (simp2R_inv R k _ _ _ _ _ _ _ _ Ha Hb Hc Hka Hkb Hkc)
      as [g' [f' [q1 [q2 [i1 [i2 [i3 [i4 [i5 [G [F [Q1 [Q2 [Q3 [Hi1 [Hi2 [Hi3 [Hi4 Hi5]]]]]]]]]]]]]]]]]].
    apply W_S with g' f'; [exact (IH i1 Hi1 _ _ G)|exact (IH i2 Hi2 _ _ F)|].
    destruct (simpR_inv R k _ _ _ _ _ _ _ _ Q1 Q2 Q3 Hi3 Hi4 Hi5)
      as [[Hk ->]|[[a [b [c [-> [-> [Es [Ha' [Hab ->]]]]]]]]|[[a [b [-> [-> [Hr ->]]]]]|[[a [j [-> [-> [Ee [Hj Hjk]]]]]]|
         [[c [s [d [j [-> [-> [Ep [Hd [Hj Hjk]]]]]]]]]|[[b [s [c [j [-> [-> [Eu [Hc' [Hj Hjk]]]]]]]]]|
         [a [-> [Hk [HI [Ea [Ez ->]]]]]]]]]]]].
    + apply SW_no, Hk.
    + apply SW_static; assumption.
    + apply SW_k1res, Hr.
    + apply SW_eta; [exact Ee|exact (IH j Hjk _ _ Hj)].
    + eapply SW_pair; [exact Ep|exact Hd|exact (IH j Hjk _ _ Hj)].
    + eapply SW_unfold; [exact Eu|exact Hc'|]. apply WALK_K1_pairv_inv, (IH j Hjk _ _ Hj).
    + apply SW_other; assumption.
  - destruct T as [f0 [f1 [y [p1 [p2 [p3 [ja [jb [jc [jd [-> [Ha [Hb [Hc [Hd [Hka [Hkb [Hkc Hkd]]]]]]]]]]]]]]]]]].
    destruct (tri2_invR R k _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hc Hd Hka Hkb Hkc Hkd)
      as [f1' [y' [i1 [i2 [F1 [Y [-> [Hi1 Hi2]]]]]]]].
    constructor; [exact (IH i1 Hi1 _ _ F1)|exact (IH i2 Hi2 _ _ Y)].
Qed.

Corollary branch_statrec_sound_eval : forall R v w, branch_statrec R @ v ==> w -> WALK R v w.
Proof. intros R v w H; destruct (eval_evaln _ _ H) as [k Hk]; exact (branch_statrec_sound R k v w Hk). Qed.

Theorem branch_statrec_iff_spec : forall R v w, branch_statrec R @ v ==> w <-> WALK R v w.
Proof. intros R v w; split; [apply branch_statrec_sound_eval|apply branch_statrec_complete]. Qed.

(** ** Every bwalk is an optimiser *)

Theorem branch_statrec_optimiser : forall R, optimiser (branch_statrec R).
Proof. intros R p q u v H; exact (branch_statrec_ext R p q (branch_statrec_sound_eval R p q H) u v). Qed.
