(** * Futamura probe 16, part D1: the carrier of the light Optimise.

    [opt_bodyL @ o @ x]: at an untagged [x], [o @ x]; at a function
    [tagged[c, Fk fun_nm r]], [tagged[o @ c, Fk fun_nm r]], with no check;
    at every other tag, [x].  It holds no ontology. *)

From Stdlib Require Import String List Bool Lia Arith.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates fut_mix fut_mix_sound.
Open Scope string_scope.
Set Default Proof Using "Type".

Local Opaque equal decode_p get_l get_r get_par get_tagged.

Definition tagpL : Combination := Eval cbn -[get_par get_l get_r fun_nm] in to_tree
  (star "o" (star "p" (star "x2"
    (''triage[Ref "x2",
              star "r" (tagger_t (op get_r @@ Ref "p") @@ (Ref "o" @@ (op get_l @@ Ref "p"))),
              Val ('K1 ('K1 ('K1 Lf)))]
       @@ (op (get_par fun_nm) @@ (op get_r @@ Ref "p")))))).

Definition opt_bodyL : Combination := Eval cbn -[get_tagged tagpL] in to_tree
  (star "o" (star "x"
    (''triage[star "x2" (Ref "o" @@ Ref "x2"),
              star "p" (star "x2" (op tagpL @@ Ref "o" @@ Ref "p" @@ Ref "x2")),
              Val ('K1 ('K1 ('K1 Lf)))]
       @@ (op get_tagged @@ Ref "x") @@ Ref "x"))).

Definition carrierL (o : Combination) : Combination := 'wait[opt_bodyL, o].

Lemma fun_guard_fwd : forall r a F A B, decode (left_of r) = Some A -> decode (right_of r) = Some B ->
  a @ F @r A ==> Sm B -> fun_guard r a @ F ==> 'K.
Proof.
  intros r a F A B HA HB H; apply wait2_eval; unfold fg_prog.
  pose proof (get_l_spec r) as Hl; pose proof (get_r_spec r) as Hr.
  pose proof (decode_p_eval (left_of r)) as DA; rewrite HA in DA; cbn [opt] in DA.
  pose proof (decode_p_eval (right_of r)) as DB; rewrite HB in DB; cbn [opt] in DB.
  pose proof (equal_eq B) as He.
  ev2.
Qed.

(** ** Forward evaluation *)

Lemma tagpL_partial : forall o, exists q, tagpL @ o ==> q.
Proof. intros o; unfold tagpL; eexists; ev2. Qed.

Lemma carrierL_untagged : forall o x y, tag_of x = None -> o @ x ==> y -> carrierL o @ x ==> y.
Proof.
  intros o x y Hx Hy; unfold carrierL; apply wait_eval; unfold opt_bodyL.
  pose proof (get_tagged_spec x) as HG; rewrite Hx in HG.
  destruct (tagpL_partial o) as [q Hq]. ev2.
Qed.

Lemma carrierL_fun : forall o c r c', o @ c ==> c' ->
  carrierL o @ 'tagged[c, Fk fun_nm r] ==> 'tagged[c', Fk fun_nm r].
Proof.
  intros o c r c' Hc; unfold carrierL; apply wait_eval; unfold opt_bodyL.
  pose proof (get_tagged_some c (Fk fun_nm r)) as HG.
  pose proof (get_l_fk c (Fk fun_nm r)) as Hl; pose proof (get_r_fk c (Fk fun_nm r)) as Hr.
  pose proof (get_par_spec fun_nm (Fk fun_nm r)) as Hp; cbn [par_of] in Hp.
  destruct (combination_eq_dec fun_nm fun_nm) as [_|]; [|congruence]; cbn [opt] in Hp.
  pose proof (tagger_eval (Fk fun_nm r) c') as Ht.
  destruct (tagpL_partial o) as [q Hq].
  Local Transparent tagpL. unfold tagpL in *. ev2.
Qed.

(** ** Inversion, with heights *)

Lemma carrierL_invn : forall o k v w, evaln k (carrierL o @ v) w ->
  (tag_of v = None /\ exists j, evaln j (o @ v) w /\ j < k) \/
  (exists c n, v = 'tagged[c,n] /\ par_of fun_nm n = None /\ w = v) \/
  (exists c r c' j, v = 'tagged[c, Fk fun_nm r] /\ evaln j (o @ c) c' /\ j < k /\ w = 'tagged[c', Fk fun_nm r]).
Proof.
  intros o k v w H; unfold carrierL, opt_bodyL in H.
  pose proof (get_tagged_spec v) as HG.
  destruct (tag_of v) as [[c n]|] eqn:E.
  - apply tag_of_some in E; subst v.
    pose proof (get_l_fk c n) as Hl; pose proof (get_r_fk c n) as Hr.
    pose proof (get_par_spec fun_nm n) as Hp.
    destruct (par_of fun_nm n) as [r|] eqn:Ep; cbn [opt] in Hp.
    + apply par_of_some in Ep; subst n.
      unfold tagpL in H. crunchm.
      right; right; do 4 eexists; split; [reflexivity|split; [eassumption|split; [lia|reflexivity]]].
    + unfold tagpL in H. crunchm.
      right; left; do 2 eexists; split; [reflexivity|split; [exact Ep|reflexivity]].
  - crunchm. left; split; [reflexivity|eexists; split; [eassumption|lia]].
Qed.
