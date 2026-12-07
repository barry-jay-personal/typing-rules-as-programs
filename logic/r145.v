(** * r145 (2026-12-07): sorts are types.
    The sorts of the proof checker (r97: N = Lf, B = Sm Lf, U = Sm (Sm (Sm Lf)), pairs Fk s1 s2)
    name exactly the values of types of the companion: Nat, Bool, the unit type Lf, products.
    type_of_sort s is that type; sorts_are_types: at a valid sort s, vals s a iff
    a : type_of_sort s in the combined ontology (r141).  So the paper can index equations by types. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree typing soundness rows functions booleans department self_typing paper_ontology fun_ontology.
From Reflect Require Import r97 r101 r141.
Open Scope string_scope.

Local Notation CO := combined_ontology.

Fixpoint type_of_sort (s : Combination) : Combination :=
  match s with
  | Lf => Nat
  | Sm Lf => Bool
  | Sm (Sm (Sm Lf)) => Lf
  | Fk a b => type_of_sort a '* type_of_sort b
  | _ => Lf
  end.

Lemma CO_nat : CO @ nat_nm @r tp CO ==> Sm D_nat.
Proof. apply CO_static. vm_compute. reflexivity. Qed.
Lemma CO_bool : CO @ bool_nm @r tp CO ==> Sm D_bool.
Proof. apply CO_static. vm_compute. reflexivity. Qed.

Lemma numeral_typed : forall n, infer CO @ numeral n ==> Sm Nat.
Proof. induction n; cbn [numeral]; [apply (infer_zero CO CO_nat)|apply (infer_succ CO CO_nat), IHn]. Qed.

Lemma tt_typed_CO : infer CO @ tt ==> Sm Bool.
Proof. eapply infer_tag; [apply concrete_is_self_typed; reflexivity|exact CO_bool|apply guard_of_bool_hit; left; reflexivity]. Qed.
Lemma ff_typed_CO : infer CO @ ff ==> Sm Bool.
Proof. eapply infer_tag; [apply concrete_is_self_typed; reflexivity|exact CO_bool|apply guard_of_bool_hit; right; reflexivity]. Qed.

Fixpoint tsize (t : Combination) : nat :=
  match t with Lf => 1 | Sm a => S (tsize a) | Fk a b => S (tsize a + tsize b) end.

Lemma nat_values : forall k a, tsize a < k -> infer CO @ a ==> Sm Nat -> exists n, a = numeral n.
Proof.
  induction k as [|k IH]; intros a Hs H; [lia|].
  destruct (no_junk CO a nat_nm H) as [f [F [D [-> [Hf [HD HG]]]]]].
  pose proof (eval_deterministic _ _ HD _ CO_nat) as E; injection E as ->.
  destruct (app2_inv _ _ _ _ HG) as [g [Hg HC]].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  destruct (nat_guard_spec _ HC) as [->| ->].
  - apply (concrete_type_forces CO) in Hf; [subst f|reflexivity]. exists 0. reflexivity.
  - destruct (carrier_snd_inv0 CO f _ Hf) as [p [-> Hp]].
    destruct (IH p) as [n ->]; [cbn in Hs; lia|exact Hp|].
    exists (S n). reflexivity.
Qed.

Lemma bool_values : forall a, infer CO @ a ==> Sm Bool -> a = tt \/ a = ff.
Proof.
  intros a H.
  destruct (no_junk CO a bool_nm H) as [f [F [D [-> [Hf [HD HG]]]]]].
  pose proof (eval_deterministic _ _ HD _ CO_bool) as E; injection E as ->.
  destruct (guard_of_bool _ HG) as [->| ->];
    (apply (concrete_type_forces CO) in Hf; [subst f|reflexivity]); [left|right]; reflexivity.
Qed.

Theorem sorts_are_types : forall s, validS s = true ->
  forall a, vals s a <-> infer CO @ a ==> Sm (type_of_sort s).
Proof.
  induction s as [|u IHu|s1 IH1 s2 IH2]; intros V a.
  - cbn [vals type_of_sort]. split.
    + intros [n ->]. apply numeral_typed.
    + intros H. exact (nat_values (S (tsize a)) a (Nat.lt_succ_diag_r _) H).
  - destruct u as [|[|[|u'|]|]|]; try discriminate V; cbn [vals type_of_sort]; split.
    + intros [-> | ->]; [apply tt_typed_CO|apply ff_typed_CO].
    + apply bool_values.
    + intros ->. apply infer_leaf.
    + apply type_Lf_inv.
  - cbn [validS] in V. apply andb_prop in V as [V1 V2]. cbn [vals type_of_sort]. split.
    + intros [x [y [-> [Hx Hy]]]]. apply pair_typed; [apply (IH1 V1)|apply (IH2 V2)]; assumption.
    + intros H. destruct (pair_type_inv CO a _ _ H) as [x [y [-> [Hx Hy]]]].
      exists x, y; split; [reflexivity|split; [apply (IH1 V1)|apply (IH2 V2)]; assumption].
Qed.

Print Assumptions sorts_are_types.
