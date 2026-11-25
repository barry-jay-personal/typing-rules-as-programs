(** * Futamura probe 16, part E: the light members of Optimise.

    [optL R = tagged[carrierL (opt_statrec R), optL_nm]], one for each set [R]
    of rules.  Each is of type [OptimiseL], is an optimiser, keeps function
    types, and is a sound optimiser; none holds the ontology. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates self_typing
  paper_ontology fun_ontology fut_mix fut7_opt fut8_crux fut9_typed fut11_walk fut11_ontology fut11_cwalk fut11_opt.
From BigStep Require Import fut16_lwalk fut16_hsound2 fut16_htypes fut16_carrier fut16_ontology.
Set Default Proof Using "Type".

Local Notation OL := OLont.

Definition optim_statrec (R : rules) : Combination := 'tagged[carrierL (opt_statrec R), optL_nm].

Theorem optim_statrec_typed : forall R, infer OL @ optim_statrec R ==> Sm OptimiseL.
Proof.
  intros R; unfold optim_statrec, OptimiseL; eapply infer_tag;
    [reflexivity|apply concrete_is_self_typed, carrierL_concrete|apply OL_optim|].
  eapply app2; [apply guard_of_pair|apply guardL_hit].
Qed.

Lemma carrierL_inv : forall o v w, carrierL o @ v ==> w ->
  (tag_of v = None /\ o @ v ==> w) \/
  (exists c n, v = 'tagged[c,n] /\ par_of fun_nm n = None /\ w = v) \/
  (exists c r c', v = 'tagged[c, Fk fun_nm r] /\ o @ c ==> c' /\ w = 'tagged[c', Fk fun_nm r]).
Proof.
  intros o v w H; destruct (eval_evaln _ _ H) as [k Hk].
  destruct (carrierL_invn _ _ _ _ Hk) as [[Hu [j [Hj _]]]|[X|[c [r [c' [j [E [Hj [_ Ew]]]]]]]]].
  - left; split; [exact Hu|exact (evaln_eval _ _ _ Hj)].
  - right; left; exact X.
  - right; right; exists c, r, c'; split; [exact E|split; [exact (evaln_eval _ _ _ Hj)|exact Ew]].
Qed.

Theorem optim_statrec_optimiser : forall R, optimiser (optim_statrec R).
Proof.
  intros R p q u v H; unfold optim_statrec in H; apply tagged_app_iff in H.
  destruct (carrierL_inv _ _ _ H) as [[_ Hq]|[[c [n [_ [_ ->]]]]|[c [r [c' [-> [Hc ->]]]]]]].
  - exact (opt_statrec_optimiser R _ _ u v Hq).
  - tauto.
  - rewrite !tagged_app_iff; exact (opt_statrec_optimiser R _ _ u v Hc).
Qed.

Lemma OptimiseL_app_lab : forall r, tp OL @ OptimiseL @r 'label[Fk fun_nm r] ==> Sm ('label[Fk fun_nm r]).
Proof. intros r; eapply (tp_abs OL); [apply OL_optim|apply elim_of_fwd, fun_elimO_hit]. Qed.

Theorem optimiseL_keeps_fun_type : forall u v w A B,
  infer OL @ u ==> Sm OptimiseL -> infer OL @ v ==> Sm (Fun A B) -> u @ v ==> w -> infer OL @ w ==> Sm (Fun A B).
Proof.
  intros u v w A B Hu Hv Hw.
  exact (tp_sound OL OLont_sound u v w OptimiseL (Fun A B) (Fun A B) Hu Hv (OptimiseL_app_Fun A B) Hw).
Qed.

Theorem optim_statrec_sound_optimiser : forall R, typed_optimiser OL (optim_statrec R).
Proof.
  intros R; split; [apply optim_statrec_optimiser|].
  intros p q H. pose proof H as H0. unfold optim_statrec in H; apply tagged_app_iff in H.
  destruct (carrierL_inv _ _ _ H) as [[Hu Hq]|[[c [n [_ [_ ->]]]]|[c [r [c' [-> [Hc ->]]]]]]].
  - exact (proj2 (opt_statrec_sound_optimiser OL R OLont_sound) p q Hq).
  - intros Tp U V HTp HU; exists Tp; split; assumption.
  - intros Tp U V HTp HU; exists Tp; split; [|exact HU].
    pose proof HTp as HT2. apply infer_inv in HT2; inversion HT2; subst;
      [|match goal with E : tag_of _ = None |- _ => cbn in E; discriminate E end].
    exact (tp_sound OL OLont_sound _ _ _ OptimiseL _ _ (optim_statrec_typed R) HTp (OptimiseL_app_lab r) H0).
Qed.

(** ** Sizes *)
Theorem optim_statrec_sizes : tree_size (optim_statrec R_mix) = 3856 /\ tree_size (optim_statrec R_mix3) = 9230.
Proof. split; vm_compute; reflexivity. Qed.
