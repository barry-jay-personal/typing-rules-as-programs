(** * Meta-theory, part 2: pick and rep' restated (2026-12-01). *)
From Stdlib Require Import String List Bool Arith Lia.
From BigStep Require Import tree typing paper_ontology booleans functions identifiers array_family department.
From Meta Require Import m1.
Local Notation PO := paper_ontology.
Local Ltac fwd := split2; evaluate2; repeat first [eassumption | progress evaluate2].

(** ** pick: Pi c:Bool. if c then A else B, for any types A and B *)
Definition pickab (a b : Combination) : Combination := 'S2['I, 'K1 (a '* b)].
Definition ifty (A B : Ty) (c : Combination) : Ty := if combination_eq_dec c tt then A else B.

Lemma pick_tt : forall a b, pickab a b @ tt ==> a.
Proof. intros a b; unfold pickab, tt. fwd. Qed.
Lemma pick_ff : forall a b, pickab a b @ ff ==> b.
Proof. intros a b; unfold pickab, ff. fwd. Qed.

Theorem pick_typed : forall a b A B, has a A -> has b B -> has (pickab a b) (TPi (TBase Bool) (ifty A B)).
Proof.
  intros a b A B Ha Hb c Hc. cbn in Hc. destruct (bool_values _ Hc) as [-> | ->].
  - exists a; split; [apply pick_tt|]. unfold ifty. destruct (combination_eq_dec tt tt); [exact Ha|contradiction].
  - exists b; split; [apply pick_ff|]. unfold ifty. destruct (combination_eq_dec ff tt) as [E|_]; [discriminate|exact Hb].
Qed.
Print Assumptions pick_typed.

(** ** rep': Pi n:Nat. Array[Nat, n] *)
From Vec Require Import rep.
Fixpoint arr (k : nat) : Combination :=
  match k with 0 => empty Nat | S k => prepend Nat (idx k) zero (arr k) end.
Lemma arr_tagged : forall k, exists f, arr k = 'tagged[f, array_tag (code Nat) (idx k)].
Proof. destruct k; eexists; reflexivity. Qed.

Local Opaque gen_empty gen_prepend.
Lemma rep_eval : forall k, rep_num @ (code Nat '* (zero '* numeral k)) ==> arr k.
Proof.
  induction k as [|k IH]; apply Z_unfold; unfold rep_num_body; cbn [numeral]; unfold zero, succ.
  - pose proof (gen_empty_eval Nat). fwd.
  - destruct (arr_tagged k) as [f Ef].
    pose proof (gen_prepend_eval Nat zero f (idx k)) as HG. rewrite <- Ef in HG.
    change (rep_num @ (code Nat '* (zero '* numeral k)) ==> arr k) in IH. unfold zero in *. pose proof (gen_empty_eval Nat). fwd.
Qed.

Lemma zero_Nat : infer PO @ zero ==> Sm Nat. Proof. apply (runp_sound 400); vm_compute; reflexivity. Qed.
(* src_type42: names_concrete removed; Nat_names' dropped *)
Lemma arr_typed : forall k, infer PO @ arr k ==> Sm (Array Nat (idx k)).
Proof.
  induction k as [|k IH]; cbn [arr].
  - exact (empty_typed PO PO_array Nat).
  - exact (prepend_typed PO PO_array Nat k zero (arr k) zero_Nat IH).
Qed.

(** Values of Nat are numerals. *)
Fixpoint sz (t : Combination) : nat := match t with Lf => 1 | Sm u => S (sz u) | Fk a b => S (sz a + sz b) end.
Lemma nat_values : forall a, infer PO @ a ==> Sm Nat -> exists k, a = numeral k.
Proof.
  intros a; remember (sz a) as s; revert a Heqs; induction s as [s IH] using lt_wf_ind; intros a Es H.
  destruct (no_junk PO _ _ H) as [c [C [D [-> [Hc [HD HG]]]]]].
  pose proof (eval_deterministic _ _ HD _ (PO_static nat_nm D_nat ltac:(vm_compute; reflexivity))) as E; inversion E; subst.
  unfold D_nat in HG. destruct (app2_inv _ _ _ _ HG) as [g [Hg HC']].
  pose proof (eval_deterministic _ _ Hg _ (guard_of_pair _ _)) as ->.
  destruct (nat_guard_spec _ HC') as [->| ->].
  - apply (concrete_type_forces PO) in Hc; [subst c|reflexivity]. exists 0; reflexivity.
  - destruct (carrier_snd_inv0 PO c _ Hc) as [p [-> Hp]].
    destruct (IH (sz p) ltac:(subst; cbn [sz]; lia) p eq_refl Hp) as [k ->]. exists (S k); reflexivity.
Qed.

Fixpoint numval (t : Combination) : nat :=
  match t with
  | Fk (Sm (Fk Lf (Fk (Sm s) (Fk Lf m)))) _ => if combination_eq_dec s 'snd then S (numval m) else 0
  | _ => 0 end.
Lemma numval_numeral : forall k, numval (numeral k) = k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [numeral]. unfold succ. cbn [numval].
  destruct (combination_eq_dec 'snd 'snd); [rewrite IH; reflexivity|contradiction]. Qed.

Definition repp : Combination := Eval cbn -[rep_num code zero Nat] in
  to_tree (star "k" (Val rep_num @@ (Val (code Nat) ''* (Val zero ''* Ref "k")))).
Local Opaque rep_num.
Lemma repp_eval : forall k, repp @ numeral k ==> arr k.
Proof. intros k. pose proof (rep_eval k). unfold repp. fwd. Qed.

(** rep' : Pi n:Nat. Array[Nat, n] *)
Theorem rep_typed : has repp (TPi (TBase Nat) (fun n => TBase (Array Nat (idx (numval n))))).
Proof.
  intros a Ha. cbn in Ha. destruct (nat_values _ Ha) as [k ->].
  exists (arr k). split; [apply repp_eval|]. cbn. rewrite numval_numeral. apply arr_typed.
Qed.
Print Assumptions rep_typed.
