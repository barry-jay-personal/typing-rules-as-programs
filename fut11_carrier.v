(** * Futamura probe 11, part D1: the carrier of Optimise, for any rewrite.

    As fut8_ontology.v, but the rewrite applied to a function's carrier
    is a run-time parameter [o] instead of [mix3]:
    [opt_bodyO @ a @ o @ x] is, at a tag [tagged[c, Fk fun_nm r]],
    [tagged[c2, Fk fun_nm r]] where [o @ c ==> c2], if [c2] is concrete
    and the function guard admits it; otherwise, and at every other
    tag, [x]; at an untagged value [x], [o @ x].  The members of [Optimise] are then
    [tagged[wait2[opt_bodyO, tp O, o], optimise_nm]], one for each
    concrete [o]. *)

From Stdlib Require Import String List Bool Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates data_types lists
  department lists_rt queries self_typing sums glam array_family gen_none paper_ontology fun_ontology.
Open Scope string_scope.
Set Default Proof Using "Type".

Local Opaque equal decode_p get_l get_r get_s get_par is_concrete isK get_tagged fg_prog.

Definition opt_fnO : Combination := Eval cbn -[is_concrete isK fg_prog] in to_tree
  (star "a" (star "o" (star "r" (star "c" (star "n" (star "x2"
    (star "c2" (op is_concrete @@ Ref "c2" @@ (op isK @@ (op fg_prog @@ Ref "r" @@ Ref "a" @@ Ref "c2")) @@ Val 'KI
                  @@ (tagger_t (Ref "n") @@ Ref "c2") @@ Ref "x2")
     @@ (Ref "o" @@ Ref "c")))))))).

Definition opt_tagpO : Combination := Eval cbn -[get_par opt_fnO fun_nm] in to_tree
  (star "a" (star "o" (star "c" (star "n" (star "x2"
    (''triage[Ref "x2",
              star "r" (op opt_fnO @@ Ref "a" @@ Ref "o" @@ Ref "r" @@ Ref "c" @@ Ref "n" @@ Ref "x2"),
              Val ('K1 ('K1 ('K1 Lf)))]
       @@ (op (get_par fun_nm) @@ Ref "n"))))))).

Definition opt_bodyO : Combination := Eval cbn -[get_tagged get_l get_r opt_tagpO] in to_tree
  (star "a" (star "o" (star "x"
    (''triage[star "x2" (Ref "o" @@ Ref "x2"),
              star "p" (star "x2" (op opt_tagpO @@ Ref "a" @@ Ref "o" @@ (op get_l @@ Ref "p") @@ (op get_r @@ Ref "p") @@ Ref "x2")),
              Val ('K1 ('K1 ('K1 Lf)))]
       @@ (op get_tagged @@ Ref "x") @@ Ref "x")))).

Lemma opt_fnO_partial : forall a o, exists p, opt_fnO @ a @r o ==> p.
Proof. intros a o; unfold opt_fnO; eexists; evaluate. Qed.

Lemma opt_fnO_partial1 : forall a, exists p, opt_fnO @ a ==> p.
Proof. intros a; unfold opt_fnO; eexists; evaluate. Qed.

Lemma opt_fnO_inv : forall a o r c n x2 w, opt_fnO @ a @r o @r r @r c @r n @r x2 ==> w ->
  exists c2 g, o @ c ==> c2 /\ fg_prog @ r @r a @r c2 ==> g /\
    w = (if concreteb c2 && is_Kb g then 'tagged[c2, n] else x2).
Proof.
  intros a o r c n x2 w H; unfold opt_fnO in H; crunch.
  match goal with H1 : o @ c ==> ?c2, H2 : fg_prog @ r ==> ?g1 |- _ => exists c2 end.
  repeat match goal with H : is_concrete @ ?x ==> _ |- _ =>
    let E := fresh in pose proof (is_concrete_spec x) as E; dedup end.
  repeat match goal with H : isK @ ?x ==> _ |- _ =>
    let E := fresh in pose proof (isK_spec x) as E; dedup end.
  eexists; split; [eassumption|split; [eapply eval_appl; [eapply eval_appl; eassumption|eassumption]|]].
  destruct (concreteb _); [destruct (is_Kb _)|]; cbn [bt andb] in *; crunch; reflexivity.
Qed.

Lemma opt_fnO_fwd : forall a o r c n x2 c2 g, o @ c ==> c2 -> fg_prog @ r @r a @r c2 ==> g ->
  opt_fnO @ a @r o @r r @r c @r n @r x2 ==> (if concreteb c2 && is_Kb g then 'tagged[c2, n] else x2).
Proof.
  intros a o r c n x2 c2 g Hm Hg; unfold opt_fnO.
  pose proof (is_concrete_spec c2) as Hc; pose proof (isK_spec g) as Hk.
  destruct (appl_inv _ _ _ _ Hg) as [g1 [Hg1 Hg2]]; destruct (app2_inv _ _ _ _ Hg1) as [g0 [Hg0 Hg3]].
  destruct (concreteb c2); [destruct (is_Kb g)|]; cbn [bt andb] in *; ev2.
Qed.

Lemma opt_tagpO_partial : forall a o, exists p, opt_tagpO @ a @r o ==> p.
Proof.
  intros a o; destruct (opt_fnO_partial a o) as [pf Hpf]; destruct (opt_fnO_partial1 a) as [pg Hpg].
  unfold opt_tagpO; eexists; ev2.
Qed.

Lemma opt_tagpO_partial1 : forall a, exists p, opt_tagpO @ a ==> p.
Proof. intros a; destruct (opt_fnO_partial1 a) as [pg Hpg]; unfold opt_tagpO; eexists; ev2. Qed.

Lemma opt_tagpO_inv : forall a o c n x2 w, opt_tagpO @ a @r o @r c @r n @r x2 ==> w ->
  w = x2 \/ exists r, n = Fk fun_nm r /\ opt_fnO @ a @r o @r r @r c @r n @r x2 ==> w.
Proof.
  intros a o c n x2 w H; unfold opt_tagpO in H.
  pose proof (get_par_spec fun_nm n) as Hp.
  destruct (par_of fun_nm n) as [r|] eqn:E; cbn [opt] in Hp; crunch;
    first [left; reflexivity
          | right; eexists; split; [apply par_of_some; eassumption|];
            repeat (eapply eval_appl; [|eassumption]); eassumption].
Qed.

Lemma opt_tagpO_fwd_fun : forall a o c r x2 w, opt_fnO @ a @r o @r r @r c @r Fk fun_nm r @r x2 ==> w ->
  opt_tagpO @ a @r o @r c @r Fk fun_nm r @r x2 ==> w.
Proof.
  intros a o c r x2 w H; unfold opt_tagpO.
  pose proof (get_par_spec fun_nm (Fk fun_nm r)) as Hp; cbn [par_of] in Hp.
  destruct (combination_eq_dec fun_nm fun_nm) as [_|]; [|congruence]; cbn [opt] in Hp.
  destruct (appl_inv _ _ _ _ H) as [q1 [Hq1 H1]]; destruct (appl_inv _ _ _ _ Hq1) as [q2 [Hq2 H2]].
  destruct (appl_inv _ _ _ _ Hq2) as [q3 [Hq3 H3]]; destruct (appl_inv _ _ _ _ Hq3) as [q4 [Hq4 H4]].
  destruct (app2_inv _ _ _ _ Hq4) as [q5 [Hq5 H5]].
  ev2.
Qed.

Lemma opt_bodyO_inv : forall a o x w, opt_bodyO @ a @r o @r x ==> w ->
  w = x \/ (tag_of x = None /\ o @ x ==> w) \/ exists c r, x = 'tagged[c, Fk fun_nm r] /\ opt_fnO @ a @r o @r r @r c @r Fk fun_nm r @r x ==> w.
Proof.
  intros a o x w H; unfold opt_bodyO in H.
  pose proof (get_tagged_spec x) as HG.
  destruct (tag_of x) as [[c n]|] eqn:E.
  - apply tag_of_some in E; subst x.
    pose proof (get_l_fk c n) as Hl; pose proof (get_r_fk c n) as Hr.
    crunch.
    match goal with H7 : _ @ 'tagged[?c0, ?n0] ==> w |- _ =>
      assert (Ht : opt_tagpO @ a @r o @r c0 @r n0 @r 'tagged[c0,n0] ==> w) by
        (repeat (eapply eval_appl; [|eassumption]); eassumption) end.
    destruct (opt_tagpO_inv _ _ _ _ _ _ Ht) as [->|[r [-> Hf]]]; [left; reflexivity|].
    right; right; do 2 eexists; split; [reflexivity|exact Hf].
  - crunch; try (right; left; split; [reflexivity|eassumption]).
Qed.

Lemma opt_bodyO_fwd_tag : forall a o c n, par_of fun_nm n = None ->
  opt_bodyO @ a @r o @r 'tagged[c, n] ==> 'tagged[c, n].
Proof.
  intros a o c n Hn; unfold opt_bodyO.
  pose proof (get_tagged_some c n) as HG.
  destruct (opt_tagpO_partial a o) as [pt Hpt]; destruct (opt_tagpO_partial1 a) as [pt1 Hpt1].
  pose proof (get_l_fk c n) as Hl; pose proof (get_r_fk c n) as Hr.
  assert (Ht : opt_tagpO @ a @r o @r c @r n @r 'tagged[c,n] ==> 'tagged[c,n]).
  { destruct (opt_fnO_partial a o) as [pf Hpf]; destruct (opt_fnO_partial1 a) as [pf1 Hpf1].
    unfold opt_tagpO; pose proof (get_par_spec fun_nm n) as Hp; rewrite Hn in Hp; cbn [opt] in Hp; ev2. }
  destruct (appl_inv _ _ _ _ Ht) as [q1 [Hq1 H1]]; destruct (appl_inv _ _ _ _ Hq1) as [q2 [Hq2 H2]].
  destruct (appl_inv _ _ _ _ Hq2) as [q3 [Hq3 H3]].
  ev2.
Qed.

Lemma opt_bodyO_fwd_untagged : forall a o x y, tag_of x = None -> o @ x ==> y -> opt_bodyO @ a @r o @r x ==> y.
Proof.
  intros a o x y Hx Hy; unfold opt_bodyO.
  pose proof (get_tagged_spec x) as HG; rewrite Hx in HG; cbn [opt] in HG.
  destruct (opt_tagpO_partial a o) as [pt Hpt]; destruct (opt_tagpO_partial1 a) as [pt1 Hpt1].
  ev2.
Qed.

Lemma opt_bodyO_fwd_fun : forall a o c r w, opt_fnO @ a @r o @r r @r c @r Fk fun_nm r @r 'tagged[c, Fk fun_nm r] ==> w ->
  opt_bodyO @ a @r o @r 'tagged[c, Fk fun_nm r] ==> w.
Proof.
  intros a o c r w H; unfold opt_bodyO.
  pose proof (get_tagged_some c (Fk fun_nm r)) as HG.
  pose proof (get_l_fk c (Fk fun_nm r)) as Hl; pose proof (get_r_fk c (Fk fun_nm r)) as Hr.
  pose proof (opt_tagpO_fwd_fun _ _ _ _ _ _ H) as Ht.
  destruct (opt_tagpO_partial1 a) as [pt1 Hpt1].
  destruct (appl_inv _ _ _ _ Ht) as [q1 [Hq1 H1]]; destruct (appl_inv _ _ _ _ Hq1) as [q2 [Hq2 H2]].
  destruct (appl_inv _ _ _ _ Hq2) as [q3 [Hq3 H3]].
  ev2.
Qed.
