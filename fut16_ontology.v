(** * Futamura probe 16, part D2: the light Optimise.

    [OptimiseL = label[optL_nm]], with the eliminator [fun_elimO] of probe
    11: [OptimiseL # (A --> B) ==> Sm (A --> B)] and nothing else.  Its
    guard admits exactly the sixteen carriers [carrierL (opt_statrec R)], one for
    each set of rules, so its members hold no ontology.  The declaration
    is sound by values: at a function [lam[c,A,B]] the member rewrites the
    carrier by the light walk, and [cwh_head_types], with the hypothesis
    [app_sound_upto k] of [decl_sound], keeps the type application
    [F # A ==> Sm B] that decides membership. *)

From Stdlib Require Import String List Bool Lia Arith.
Import ListNotations.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates data_types lists
  department lists_rt queries self_typing sums glam array_family gen_none paper_ontology fun_ontology fut_mix
  fut11_walk fut11_ontology.
From BigStep Require Import fut16_lwalk fut16_hsound2 fut16_htypes fut16_carrier.
Open Scope string_scope.
Set Default Proof Using "Type".

Local Opaque equal decode_p get_l get_r get_s get_par is_concrete isK get_tagged fg_prog get_label fun_elimO.

(** ** The sixteen certified rewrites *)

Definition bools : list bool := [true; false].
Definition all16 : list rules :=
  List.flat_map (fun a => List.flat_map (fun b => List.flat_map (fun c => List.map (fun d => mk_rules a b c d) bools) bools) bools) bools.
Lemma all16_complete : forall R, In R all16.
Proof. intros [[|] [|] [|] [|]]; cbn; tauto. Qed.

Definition carriersL : list Combination := List.map (fun R => carrierL (opt_statrec R)) all16.

Lemma carrierL_concrete : forall R, concreteb (carrierL (opt_statrec R)) = true.
Proof. intros [[|] [|] [|] [|]]; vm_compute; reflexivity. Qed.

Definition gnil : Combination := 'K1 'KI.
Definition gcons (c g : Combination) : Combination := Eval cbn -[equal] in to_tree
  (star "C" (op equal @@ Ref "C" @@ Val c @@ Val 'K @@ (Val g @@ Ref "C"))).

Lemma gcons_spec : forall c g C b, g @ C ==> b -> gcons c g @ C ==> (if combination_eq_dec C c then 'K else b).
Proof.
  intros c g C b H; unfold gcons. pose proof (equal_bt' C c) as He.
  destruct (combination_eq_dec C c); ev2.
Qed.

Definition guardL : Combination := fold_right gcons gnil carriersL.

Definition inb (C : Combination) (l : list Combination) : bool :=
  existsb (fun c => if combination_eq_dec C c then true else false) l.

Lemma fold_guard_spec : forall l C, fold_right gcons gnil l @ C ==> (if inb C l then 'K else 'KI).
Proof.
  induction l as [|c l IH]; intros C; cbn [fold_right inb existsb].
  - unfold gnil; apply eval_k.
  - pose proof (gcons_spec c (fold_right gcons gnil l) C _ (IH C)) as H.
    unfold inb in *. destruct (combination_eq_dec C c); cbn [orb]; exact H.
Qed.

Lemma guardL_inv : forall C, guardL @ C ==> 'K -> exists R, C = carrierL (opt_statrec R).
Proof.
  intros C H. pose proof (eval_deterministic _ _ H _ (fold_guard_spec carriersL C)) as E.
  destruct (inb C carriersL) eqn:Ei; [|discriminate].
  unfold inb in Ei. apply existsb_exists in Ei as [c [Hc Ec]].
  destruct (combination_eq_dec C c) as [->|]; [|discriminate].
  unfold carriersL in Hc. apply in_map_iff in Hc as [R [<- _]]. eauto.
Qed.

Lemma guardL_hit : forall R, guardL @ carrierL (opt_statrec R) ==> 'K.
Proof.
  intros R. pose proof (fold_guard_spec carriersL (carrierL (opt_statrec R))) as H.
  assert (Ei : inb (carrierL (opt_statrec R)) carriersL = true).
  { unfold inb. apply existsb_exists. exists (carrierL (opt_statrec R)); split.
    - unfold carriersL; apply (in_map (fun R => carrierL (opt_statrec R))), all16_complete.
    - destruct (combination_eq_dec _ _); [reflexivity|congruence]. }
  rewrite Ei in H; exact H.
Qed.

(** ** The declaration *)

Definition optL_nm : Combination := Nat.iter 51 Sm Lf.
Definition OptimiseL : Combination := 'label[optL_nm].
Definition D_L : Combination := guardL '* fun_elimO.

Definition optim_statrec_entry : Combination := Eval cbn -[equal optL_nm guardL fun_elimO] in to_tree
  (star "n" (star "a"
    (op equal @@ Ref "n" @@ Val optL_nm @@ (Val Lf @@ (Val guardL ''* Val fun_elimO)) @@ Val Lf))).

Local Opaque guardL.

Lemma optim_statrec_entry_inv : forall n a D, optim_statrec_entry @ n @r a ==> Sm D -> n = optL_nm /\ D = D_L.
Proof.
  intros n a D H; unfold optim_statrec_entry in H.
  pose proof (equal_bt n optL_nm) as He; inv_out He.
  destruct (combination_eq_dec n optL_nm) as [->|]; cbn [bt] in *; crunch; try (split; reflexivity).
Qed.

Lemma optim_statrec_entry_hit : forall a, optim_statrec_entry @ optL_nm @r a ==> Sm D_L.
Proof. intros a; unfold optim_statrec_entry; pose proof (equal_eq optL_nm) as He; ev2. Qed.

Lemma optim_statrec_entry_miss : forall n a, n <> optL_nm -> optim_statrec_entry @ n @r a ==> Lf.
Proof. intros n a Hn; unfold optim_statrec_entry; pose proof (equal_neq _ _ Hn) as He; ev2. Qed.

Lemma optim_statrec_entry_partial : forall n, exists p, optim_statrec_entry @ n ==> p.
Proof.
  intros n; destruct (combination_eq_dec n optL_nm) as [->|Hn].
  - destruct (appl_inv _ _ _ _ (optim_statrec_entry_hit Lf)) as [p [Hp _]]; exists p; exact Hp.
  - destruct (appl_inv _ _ _ _ (optim_statrec_entry_miss n Lf Hn)) as [p [Hp _]]; exists p; exact Hp.
Qed.

Definition OL_fam : Combination := alt optim_statrec_entry F_fam.
Definition OLont : Combination := rows_f FO_rows OL_fam.
Local Notation OL := OLont.

Lemma OL_fam_partial : forall n, exists p, OL_fam @ n ==> p.
Proof. intros n; apply alt_partial, optim_statrec_entry_partial. Qed.

Ltac not_optim := let E := fresh in intro E; unfold optL_nm in E; cbn in E; discriminate E.

Lemma OL_optim : OL @ optL_nm @r tp OL ==> Sm (D_L).
Proof.
  unfold OLont; apply rows_f_miss; [reflexivity|].
  apply alt_some; [apply optim_statrec_entry_hit|apply F_fam_partial].
Qed.

Lemma OL_static : forall n D, lookup P_rows n = Some D -> OL @ n @r tp OL ==> Sm D.
Proof.
  intros n D H; destruct (OL_fam_partial n) as [p Hp]; unfold OLont; eapply rows_f_hit; [eassumption|].
  unfold FO_rows, PO_rows; rewrite !lookup_app, H; reflexivity.
Qed.

Lemma OL_fam_F : forall n a v, n <> optL_nm -> F_fam @ n @r a ==> v -> OL_fam @ n @r a ==> v.
Proof. intros n a v Hn H; unfold OL_fam; apply alt_none; [apply optim_statrec_entry_miss, Hn|exact H]. Qed.

Lemma OL_fam_miss : forall n v, lookup FO_rows n = None -> OL_fam @ n @r tp OL ==> v -> OL @ n @r tp OL ==> v.
Proof. intros n v HL H; unfold OLont; apply rows_f_miss; assumption. Qed.

Lemma OL_update : OL @ update_nm @r tp OL ==> Sm (D_upd update_nm (tp OL)).
Proof.
  apply OL_fam_miss; [reflexivity|]. apply OL_fam_F; [not_optim|].
  apply alt_some; [apply alt_some; [apply P_fam_update|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Lemma OL_list : forall r, OL @ list_tag r @r tp OL ==> Sm (D_list r).
Proof.
  intros r; apply OL_fam_miss; [reflexivity|]. apply OL_fam_F; [not_optim|].
  apply alt_some; [apply alt_some; [apply P_fam_list|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Lemma OL_query : forall r, concreteb r = true -> OL @ query_tag r @r tp OL ==> Sm (D_query r (tp OL)).
Proof.
  intros r Hr; apply OL_fam_miss; [reflexivity|]. apply OL_fam_F; [not_optim|].
  apply alt_some; [apply alt_some; [apply P_fam_query; exact Hr|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Lemma OL_sum : forall r, OL @ Fk sum_nm r @r tp OL ==> Sm (D_sum r).
Proof.
  intros r; apply OL_fam_miss; [reflexivity|]. apply OL_fam_F; [not_optim|].
  apply alt_some; [apply alt_some; [apply P_fam_sum|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Lemma OL_opt : forall r, OL @ opt_tag r @r tp OL ==> Sm (D_opt r).
Proof.
  intros r; apply OL_fam_miss; [reflexivity|]. apply OL_fam_F; [not_optim|].
  apply alt_some; [apply alt_some; [apply P_fam_opt|apply arr_fam_partial]|apply fam_fun_partial].
Qed.

Local Transparent get_par.
Lemma OL_fun : forall r, OL @ Fk fun_nm r @r tp OL ==> Sm (fun_D r (tp OL)).
Proof.
  intros r; apply OL_fam_miss; [reflexivity|]. apply OL_fam_F; [not_optim|].
  apply alt_none; [apply PO_fam_miss_fun; left; reflexivity|].
  unfold fam_fun; apply alt_some; [apply fun_entry_hit|].
  apply alt_partial. pose proof (get_par_spec mkfun_nm (Fk fun_nm r)) as Hp; cbn [par_of] in Hp.
  destruct (combination_eq_dec mkfun_nm fun_nm) as [E|]; [discriminate|]; cbn [opt] in Hp.
  Local Transparent is_concrete. unfold mkfun_entry; eexists; ev2.
Qed.
Local Opaque get_par is_concrete.

Lemma OL_array : forall r, OL @ Fk array_nm r @r tp OL ==> Sm (D_array r).
Proof.
  intros r; apply OL_fam_miss; [reflexivity|]. apply OL_fam_F; [not_optim|].
  apply alt_some; [|apply fam_fun_partial]. unfold PO_fam.
  apply alt_none; [apply P_fam_miss_array|].
  unfold arr_fam; apply alt_some; [apply array_entry_hit|]. unfold no_rows; eexists; evaluate.
Qed.


Theorem OptimiseL_app_Fun : forall A B, tp OL @ OptimiseL @r Fun A B ==> Sm (Fun A B).
Proof.
  intros A B; eapply (tp_abs OL); [apply OL_optim|].
  apply elim_of_fwd. unfold Fun, fun_tag. apply fun_elimO_hit.
Qed.

Theorem OptimiseL_app_inv : forall U V, tp OL @ OptimiseL @r U ==> Sm V -> V = U /\ is_fun_type U.
Proof.
  intros U V H; apply tp_inv in H; inversion H; subst;
    try (match goal with H' : label_of _ = None |- _ => cbn in H'; discriminate end).
  match goal with H1 : OL @ _ @r _ ==> Sm ?D |- _ =>
    pose proof (eval_deterministic _ _ H1 _ OL_optim) as E; inversion E; subst end.
  match goal with H2 : elim_of @ _ @r _ @r _ @r _ ==> _ |- _ =>
    apply elim_of_inv, fun_elimO_inv in H2; exact H2 end.
Qed.


(** ** Soundness of the declaration, step-indexed *)

Theorem optim_statrec_decl_sound : decl_sound OL optL_nm D_L.
Proof.
  intros k C U V c v w HC HE Hc Hv Hk Hw.
  apply elim_of_inv, fun_elimO_inv in HE; destruct HE as [-> [r0 ->]].
  destruct (app2_inv _ _ _ _ HC) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  destruct (guardL_inv _ HC') as [R ->].
  apply (concrete_type_forces OL) in Hc; [subst c|apply carrierL_concrete].
  destruct (carrierL_invn _ _ _ _ Hw) as [[Hu _]|[[cc [n [-> [Hn ->]]]]|[cf [r [cf' [j [-> [Hj [Hjk ->]]]]]]]]].
  - destruct (no_junk OL v _ Hv) as [f [F [D [-> _]]]]. cbn in Hu; discriminate.
  - exact Hv.
  - apply infer_inv in Hv; inversion Hv; subst;
      [|match goal with E : tag_of _ = None |- _ => cbn in E; discriminate E end].
    match goal with HD : OLont @ _ @r tp OLont ==> Sm ?D0 |- _ =>
      pose proof (eval_deterministic _ _ HD _ (OL_fun r0)) as E0; inversion E0; subst D0 end.
    match goal with HG : guard_of @ _ @r _ ==> 'K |- _ => destruct (app2_inv _ _ _ _ HG) as [g' [Hg' HG']] end.
    unfold fun_D in Hg'. pose proof (eval_deterministic _ _ Hg' _ (guard_of_pair _ _)) as E1; subst g'.
    destruct (fun_guard_inv _ _ _ HG') as [A [B [HA [HB HT]]]].
    assert (Hjk' : j <= k) by lia.
    pose proof (opt_statrec_sound_h R j k cf cf' Hjk' Hj) as HCW.
    match goal with HF : infer OLont @ cf ==> Sm ?F0 |- _ =>
      destruct (cwh_head_types OLont R k Hk cf cf' HCW F0 A B HF HT) as [F' [HF' HT']] end.
    eapply infer_tag; [assumption|exact HF'|apply OL_fun|].
    eapply app2; [apply guard_of_pair|]. exact (fun_guard_fwd r0 (tp OL) F' A B HA HB HT').
Qed.

(** ** Soundness of the ontology *)

Theorem OLont_sound : ontology_sound OL.
Proof.
  intros n D H.
  destruct (rows_f_inv _ _ _ _ _ H) as [[D' [HL E]]|[_ HF]].
  - inversion E; subst. unfold FO_rows, PO_rows in HL; rewrite !lookup_app in HL.
    destruct (lookup P_rows n) as [D0|] eqn:HL0.
    + inversion HL; subst. apply (paper_parts_sound OL OL_static OL_update OL_list OL_query OL_sum); left; exact HL0.
    + cbn [lookup] in HL; destruct (combination_eq_dec gen_prepend_nm n) as [<-|Hn].
      * inversion HL; subst. apply gpre_decl_sound, OL_array.
      * destruct (combination_eq_dec gen_empty_nm n) as [<-|Hn2].
        -- inversion HL; subst. apply gemp_decl_sound, OL_array.
        -- destruct (combination_eq_dec gen_none_nm n) as [<-|Hn3].
           ++ inversion HL; subst. apply gen_none_decl_sound, OL_opt.
           ++ destruct (combination_eq_dec gen_lam_nm n) as [<-|Hn4]; [|discriminate HL].
              inversion HL; subst. apply glam_decl_sound, OL_fun.
  - unfold OL_fam in HF.
    destruct (alt_inv _ _ _ _ _ HF) as [[D' [H0 E]]|[[H0 HF']|[x [y [_ E]]]]]; [|..|discriminate].
    { inversion E; subst. destruct (optim_statrec_entry_inv _ _ _ H0) as [-> ->]. apply optim_statrec_decl_sound. }
    unfold F_fam in HF'.
    destruct (alt_inv _ _ _ _ _ HF') as [[D' [H1 E]]|[[H1 H2]|[x [y [_ E]]]]]; [|..|discriminate].
    + inversion E; subst. unfold PO_fam in H1.
      destruct (alt_inv _ _ _ _ _ H1) as [[D2 [H3 E']]|[[H3 H4]|[x [y [_ E']]]]]; [|..|discriminate].
      * inversion E'; subst. apply (paper_parts_sound OL OL_static OL_update OL_list OL_query OL_sum); right; exact H3.
      * destruct (arr_fam_inv _ _ _ H4) as [r [-> ->]]. apply array_decl_sound.
    + destruct (fam_fun_inv _ _ _ H2) as [[r [-> ->]]|[r [-> [Hc ->]]]].
      * apply decl_sound_by_typing_values, fun_decl_sound_by_typing.
      * eapply ctor_decl_sound; [cbn; exact Hc|apply OL_fun|apply guard_of_pair].
Qed.

Theorem OLont_concrete : concrete OL.
Proof. apply concreteb_spec; vm_compute; reflexivity. Qed.
