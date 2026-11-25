(** * Futamura probe 19, part C5: soundness in the light ontology, the
    carrier optimiser, and partial evaluation with the untagging walk. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates self_typing
  paper_ontology fun_ontology fut_mix fut5_mix fut6_pe fut7_opt fut8_crux fut9_typed fut11_walk fut11_twalk fut11_cwalk.
From BigStep Require Import fut16_lwalk fut16_hsound2 fut16_htypes fut16_carrier fut16_ontology fut16_opt.
From BigStep Require Import fut19_uwalk fut19_usound fut19_usound2 fut19_utypes.
Open Scope string_scope.
Set Default Proof Using "Type".

Local Notation OL := OLont.

Theorem OL_fun_by_typing : fun_by_typing OL.
Proof.
  intros r D H. pose proof (eval_deterministic _ _ H _ (OL_fun r)) as E; inversion E; subst.
  apply fun_decl_sound_by_typing.
Qed.

Theorem uwalk_sound_OL : forall R, typed_optimiser OL (uwalk R).
Proof. intros R; apply uwalk_sound_optimiser; [apply OLont_sound|apply OL_fun_by_typing]. Qed.

(** ** The carrier: the untagging walk, also inside functions *)

(** [ucarrier R @ x]: at an untagged [x], [uwalk R @ x]; at a function
    [lam[c,A,B]], [lam[uwalk R @ c, A, B]]; at every other tag, [x]. *)
Definition ucarrier (R : rules) : Combination := carrierL (uwalk R).

Theorem ucarrier_optimiser : forall R, optimiser (ucarrier R).
Proof.
  intros R p q u v H; unfold ucarrier in H.
  destruct (carrierL_inv _ _ _ H) as [[_ Hq]|[[c [n [_ [_ ->]]]]|[c [r [c' [-> [Hc ->]]]]]]].
  - exact (uwalk_optimiser R _ _ u v Hq).
  - tauto.
  - rewrite !tagged_app_iff; exact (uwalk_optimiser R _ _ u v Hc).
Qed.

(** At a function, the carrier keeps the type itself. *)
Lemma ucarrier_fun_typed : forall R c r c' T, infer OL @ 'tagged[c, Fk fun_nm r] ==> Sm T ->
  uwalk R @ c ==> c' -> infer OL @ 'tagged[c', Fk fun_nm r] ==> Sm T.
Proof.
  intros R c r c' T Hv Hw.
  apply infer_inv in Hv; inversion Hv as [| |c0 n F D Hn Hc HD HG|u1 u2 U1 U2 E _ _ _]; subst;
    [|cbn in E; discriminate E].
  pose proof (eval_deterministic _ _ HD _ (OL_fun r)) as E0; inversion E0; subst D; clear E0.
  destruct (app2_inv _ _ _ _ HG) as [g' [Hg' HG']].
  pose proof (eval_deterministic _ _ Hg' _ (guard_of_pair _ _)) as E1; subst g'.
  destruct (fun_guard_inv _ _ _ HG') as [A [B [HA [HB HT]]]].
  destruct (proj2 (uwalk_sound_OL R) c c' Hw F A B Hc HT) as [F' [HF' HT']].
  eapply infer_tag; [assumption|exact HF'|apply OL_fun|].
  eapply app2; [apply guard_of_pair|]. exact (fun_guard_fwd r (tp OL) F' A B HA HB HT').
Qed.

Theorem ucarrier_sound_OL : forall R, typed_optimiser OL (ucarrier R).
Proof.
  intros R; split; [apply ucarrier_optimiser|].
  intros p q H; unfold ucarrier in H.
  destruct (carrierL_inv _ _ _ H) as [[Hu Hq]|[[c [n [_ [_ ->]]]]|[c [r [c' [-> [Hc ->]]]]]]].
  - exact (proj2 (uwalk_sound_OL R) p q Hq).
  - intros Tp U V HTp HU; exists Tp; split; assumption.
  - intros Tp U V HTp HU; exists Tp; split; [exact (ucarrier_fun_typed R c r c' Tp HTp Hc)|exact HU].
Qed.

Theorem ucarrier_keeps_fun : forall R p q A B, infer OL @ p ==> Sm (Fun A B) -> ucarrier R @ p ==> q ->
  infer OL @ q ==> Sm (Fun A B).
Proof.
  intros R p q A B Hp H; unfold ucarrier in H.
  destruct (no_junk OL p _ Hp) as [c [F [D [-> _]]]].
  destruct (carrierL_inv _ _ _ H) as [[Hu _]|[[c0 [n [E [_ ->]]]]|[c0 [r [c' [E [Hc ->]]]]]]].
  - cbn in Hu; discriminate.
  - exact Hp.
  - injection E as <- E2. rewrite <- E2 in *. exact (ucarrier_fun_typed R c _ c' _ Hp Hc).
Qed.

(** ** Partial evaluation with the untagging walk *)

Definition pe_uwalk (R : rules) : Combination := Eval cbn -[uwalk pair_comb] in to_tree
  (star "p" (star "s" (Val (uwalk R) @@ ''S2[''K1 (Ref "p"), op pair_comb @@ Ref "s"]))).

Theorem pe_uwalk_concrete : forall R, concreteb (pe_uwalk R) = true.
Proof. intros [[|] [|] [|] [|]]; vm_compute; reflexivity. Qed.

Local Opaque uwalk pair_comb.

Lemma pe_uwalk_iff : forall R p s q, pe_uwalk R @ p @r s ==> q <-> uwalk R @ 'S2['K1 p, pairv s] ==> q.
Proof.
  intros R p s q; pose proof (pair_eval s) as Hp; split; intros H.
  - unfold pe_uwalk in H. crunch.
  - unfold pe_uwalk. ev2.
Qed.

Theorem pe_uwalk_correct : forall R p s q d v, pe_uwalk R @ p @r s ==> q ->
  (q @ d ==> v <-> p @ (s '* d) ==> v).
Proof.
  intros R p s q d v Hq. apply pe_uwalk_iff in Hq.
  rewrite <- staged_iff. split; intro H; apply (uwalk_optimiser R _ _ d v Hq); exact H.
Qed.

Theorem pe_uwalk_sound : forall R p s q T U V, pe_uwalk R @ p @r s ==> q ->
  infer OL @ 'S2['K1 p, pairv s] ==> Sm T -> tp OL @ T @r U ==> Sm V ->
  exists T', infer OL @ q ==> Sm T' /\ tp OL @ T' @r U ==> Sm V.
Proof.
  intros R p s q T U V Hq HT HV. apply pe_uwalk_iff in Hq.
  exact (proj2 (uwalk_sound_OL R) _ _ Hq T U V HT HV).
Qed.
