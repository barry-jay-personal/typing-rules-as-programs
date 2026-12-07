(** * Futamura probe 11, part J4: the checked bwalk is a typed optimiser.

    [cwalk_sound]: every evaluation of [cwalk O R] lies in [CW O R].
    [cwalk_typed_optimiser]: for every ontology sound by values, the
    checked bwalk is a typed optimiser, whatever the rules [R].
    [opt_cwalk_typed_optimiser]: its member of [Optimise] is a typed
    optimiser too, with no side condition. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness functions updates fut_mix fut_mix_sound fut5_mix fut6_mix.
From BigStep Require Import fut6_sound1 fut6_sound2 fut7_opt fut9_typed.
From BigStep Require Import fut11_walk fut11_sound3 fut11_gsound fut11_twalk fut11_cwalk fut11_csound.
Set Default Proof Using "Type".

Local Opaque equal get_k1 read_Z rc rs shape_chk zshape_chk pair_comb get_tagged resv.
Local Opaque zR pR iR kR simpR simp2R tri2 mixbR scR tcO chkT infer cwb cwalk.

Theorem cwalk_sound : forall O R k v w, evaln k (cwalk O R @ v) w -> CW O R v w.
Proof.
  intros O R; induction k as [k IH] using lt_wf_ind; intros v w H.
  destruct (cwalk_inv_Z _ _ _ _ _ H) as [j1 [j2 [g [H1 [H2 [Hj1 Hj2]]]]]].
  destruct (cwb_inv O R k _ _ _ _ _ H1 H2 Hj1 Hj2) as [->|[S|T]]; [apply CW_keep| |].
  - destruct S as [g0 [f0 [p1 [p2 [ja [jb [jc [-> [Et [Ha [Hb [Hc [Hka [Hkb Hkc]]]]]]]]]]]]]].
    destruct (sc_inv R _ k _ _ _ _ _ _ _ _ Ha Hb Hc Hka Hkb Hkc)
      as [q1 [q2 [w0 [i1 [i2 [i3 [Q1 [Q2 [Q3 [Hi1 [Hi2 [Hi3 Hor]]]]]]]]]]]].
    destruct Hor as [[Hr ->]| ->]; [|apply CW_keep].
    destruct (simp2R_inv_g R _ k _ _ _ _ _ _ _ _ Q1 Q2 Q3 Hi1 Hi2 Hi3)
      as [g' [f' [r1 [r2 [l1 [l2 [l3 [l4 [l5 [G [F [R1 [R2 [R3 [Hl1 [Hl2 [Hl3 [Hl4 Hl5]]]]]]]]]]]]]]]]]].
    apply CW_S with g' f'; [exact Et|exact (IH l1 Hl1 _ _ G)|exact (IH l2 Hl2 _ _ F)| |exact Hr].
    destruct (simpR_inv_g R _ k _ _ _ _ _ _ _ _ R1 R2 R3 Hl3 Hl4 Hl5)
      as [[Hk ->]|[[a [b [c [-> [-> [Es [Ha' [Hab ->]]]]]]]]|[[a [b [-> [-> [Hr' ->]]]]]|[[a [j [-> [-> [Ee [Hj Hjk]]]]]]|
         [[c [s [d [j [-> [-> [Ep [Hd [Hj Hjk]]]]]]]]]|[[b [s [c [j [-> [-> [Eu [Hc' [Hj Hjk]]]]]]]]]|
         [a [-> [Hk [HI [Ea [Ez ->]]]]]]]]]]]].
    + apply CSW_no, Hk.
    + apply CSW_static; assumption.
    + apply CSW_k1res, Hr'.
    + apply CSW_eta; [exact Ee|exact (IH j Hjk _ _ Hj)].
    + eapply CSW_pair; [exact Ep|exact Hd|exact (IH j Hjk _ _ Hj)].
    + eapply CSW_unfold; [exact Eu|exact Hc'|exact (IH j Hjk _ _ Hj)].
    + apply CSW_other; assumption.
  - destruct T as [f0 [f1 [y [p1 [p2 [p3 [ja [jb [jc [jd [-> [Ha [Hb [Hc [Hd [Hka [Hkb [Hkc Hkd]]]]]]]]]]]]]]]]]].
    destruct (tc_inv O _ k _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hc Hd Hka Hkb Hkc Hkd)
      as [q1 [q2 [q3 [t [i1 [i2 [i3 [i4 [Q1 [Q2 [Q3 [Q4 [Hi1 [Hi2 [Hi3 [Hi4 Hor]]]]]]]]]]]]]]]].
    destruct Hor as [[r [Hinf [Ok ->]]]| ->]; [|apply CW_keep].
    destruct (tri2_invR_g _ k _ _ _ _ _ _ _ _ _ _ _ Q1 Q2 Q3 Q4 Hi1 Hi2 Hi3 Hi4)
      as [f1' [y' [l1 [l2 [F1 [Y [-> [Hl1 Hl2]]]]]]]].
    destruct r as [|T|a b]; [discriminate Ok| |discriminate Ok].
    destruct T as [|u|X1 X2]; [discriminate Ok|discriminate Ok|].
    cbn [okT] in Ok.
    apply CW_tri; [exact (IH l1 Hl1 _ _ F1)|exact (IH l2 Hl2 _ _ Y)|exists (Fk X1 X2); exact Hinf|].
    intros X1a X1b _ Hb' _.
    apply infer_inv in Hinf; inversion Hinf; subst.
    match goal with H0 : infer O @ Fk f0 f1' ==> Sm ?Z |- _ =>
      pose proof (eval_deterministic _ _ Hb' _ H0) as E; inversion E; subst end.
    destruct (reservedb X1) eqn:ER; [discriminate Ok|reflexivity].
Qed.

Corollary cwalk_sound_eval : forall O R v w, cwalk O R @ v ==> w -> CW O R v w.
Proof. intros O R v w H; destruct (eval_evaln _ _ H) as [k Hk]; exact (cwalk_sound O R k v w Hk). Qed.

Theorem cwalk_optimiser : forall O R, optimiser (cwalk O R).
Proof. intros O R p q u v H; exact (cw_ext O R p q (cwalk_sound_eval O R p q H) u v). Qed.

Theorem cwalk_typed_optimiser : forall O R, ontology_sound O -> typed_optimiser O (cwalk O R).
Proof.
  intros O R HO; split; [apply cwalk_optimiser|].
  intros p q H; exact (proj2 (cw_app_typed_rewrite O R HO p q (cwalk_sound_eval O R p q H))).
Qed.
