(** * Futamura probe 2, part 2: why the restriction, and a checker for it.

    - A value's type changes under [mix] ([mix_changes_value_type]), so the
      theorem is about expressions, with the rewritten value as a head.
    - Without the restriction, expression types are lost: [mix] can make a
      label ([mix_creates_label_untyped]), and can make an untypable value in
      a triage branch that the type application never visits
      ([mix_unvisited_branch_untyped]), and can make the left part of a
      triage's type look like a tag ([mix_triage_left_untyped]).
    - [tmix_chk] runs [mix] while checking the restriction; when it
      succeeds, [TMIX] holds ([tmix_chk_sound]). *)

From Stdlib Require Import String List Bool Lia Arith.
Import ListNotations.
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates self_typing paper_ontology fut_mix fut_mix_sound3 fut_tmix.
Set Default Proof Using "Type".

Local Notation PO := paper_ontology.
Ltac by_runK := apply (runp_sound 40); match goal with |- _ = ?r => tryif has_evar r then (vm_compute; reflexivity) else vm_done end.

(** ** The value type changes *)

Theorem mix_changes_value_type :
  infer PO @ ex_redex ==> Sm ex_redex /\ mix @ ex_redex ==> ('K1 ('K1 'K)) /\
  infer PO @ ('K1 ('K1 'K)) ==> Sm ('K1 ('K1 'K)) /\ ex_redex <> ('K1 ('K1 'K)).
Proof.
  split; [apply concrete_is_self_typed; reflexivity|split; [exact mix_redex|split]].
  - apply concrete_is_self_typed; reflexivity.
  - discriminate.
Qed.

(** ** Without the restriction *)

(** [mix] makes the label [Bool] from [S2[K, S2[K1 Lf, K1 n3]]], since
    [Lf @ n3 = Sm n3 = bool_nm]. *)
Definition n3 : Combination := Sm (Sm (Sm Lf)).
Definition ex_label : Combination := 'S2['K, 'S2['K1 Lf, 'K1 n3]].

Theorem mix_creates_label_untyped :
  infer_expression PO @ (ex_label @ tt) ==> Sm Bool /\
  mix @ ex_label ==> Bool /\
  infer_expression PO @ (Bool @ tt) ==> Lf.
Proof. split; [|split]; by_runK. Qed.

(** [mix] computes the static application in a branch that the type
    application at a leaf never visits; its value is a bare label. *)
Definition ex_branch : Combination := 'triage[Lf, 'S2['K1 (Sm (Sm 'K)), 'K1 ('K1 bool_nm)], Lf].

Theorem mix_unvisited_branch_untyped :
  infer_expression PO @ (ex_branch @ Lf) ==> Sm Lf /\
  mix @ ex_branch ==> ('triage[Lf, 'K1 Bool, Lf]) /\
  infer_expression PO @ ('triage[Lf, 'K1 Bool, Lf] @ Lf) ==> Lf.
Proof. split; [|split]; by_runK. Qed.

(** At a triage, [mix] can turn the left part of the type into a tag
    shape: here the branch [wait[succ_fn, zero]] becomes the numeral one,
    of type Nat, so the left part of the triage's type becomes
    [Fk (Sm (K1 Lf)) Nat], which type application reads as a tag. *)
Definition ex_tri : Combination := 'triage[Sm ('K1 Lf), 'wait[succ_fn, zero], Lf].

Theorem mix_triage_left_untyped :
  infer_expression PO @ (ex_tri @ Lf) ==> Sm (Sm ('K1 Lf)) /\
  mix @ ex_tri ==> ('triage[Sm ('K1 Lf), succ zero, Lf]) /\
  infer PO @ ('triage[Sm ('K1 Lf), succ zero, Lf]) ==> Sm ('triage[Sm ('K1 Lf), Nat, Lf]) /\
  infer_expression PO @ ('triage[Sm ('K1 Lf), succ zero, Lf] @ Lf) ==> Lf.
Proof. split; [|split; [|split]]; by_runK. Qed.

(** ** The checker *)

Section Checker.
Variable O : Combination.
(** An evaluator, sound for evaluation (instantiated with [runp 40]). *)
Variable ev : Combination -> option Combination.
Hypothesis ev_sound : forall e v, ev e = Some v -> e ==> v.

Definition typedb (v : Combination) : bool :=
  match ev (infer O @ v) with Some (Sm _) => true | _ => false end.

Lemma typedb_sound : forall v, typedb v = true -> exists V, infer O @ v ==> Sm V.
Proof using ev_sound.
  intros v H; unfold typedb in H.
  destruct (ev (infer O @ v)) as [[|V|a b]|] eqn:E; try discriminate.
  exists V; exact (ev_sound _ _ E).
Qed.

Definition keeps_unreserved (v w : Combination) : bool := implb (negb (reservedb v)) (negb (reservedb w)).

Lemma keeps_unreserved_sound : forall v w, keeps_unreserved v w = true -> reservedb v = false -> reservedb w = false.
Proof. intros v w H Hv; unfold keeps_unreserved in H; rewrite Hv in H; cbn in H; destruct (reservedb w); [discriminate|reflexivity]. Qed.

Definition tri_left_ok (f0 f1 f1' : Combination) : bool :=
  match ev (infer O @ Fk f0 f1) with
  | Some (Sm X) =>
      if reservedb X then true
      else match ev (infer O @ Fk f0 f1') with Some (Sm X') => negb (reservedb X') | _ => false end
  | Some _ => true
  | None => false
  end.

Lemma tri_left_ok_sound : forall f0 f1 f1', tri_left_ok f0 f1 f1' = true ->
  forall X1 X1', infer O @ Fk f0 f1 ==> Sm X1 -> infer O @ Fk f0 f1' ==> Sm X1' -> reservedb X1 = false -> reservedb X1' = false.
Proof using ev_sound.
  intros f0 f1 f1' H X1 X1' H1 H1' Hr; unfold tri_left_ok in H.
  destruct (ev (infer O @ Fk f0 f1)) as [r|] eqn:E; [|discriminate].
  pose proof (eval_deterministic _ _ (ev_sound _ _ E) _ H1) as ->.
  rewrite Hr in H.
  destruct (ev (infer O @ Fk f0 f1')) as [[|X'|a b]|] eqn:E'; try discriminate.
  pose proof (eval_deterministic _ _ (ev_sound _ _ E') _ H1') as E2; inversion E2; subst.
  destruct (reservedb X1'); [discriminate|reflexivity].
Qed.

Fixpoint tmix_chk (n : nat) (v : Combination) : option Combination :=
  match n with
  | 0 => None
  | S n' =>
    match v with
    | Lf => Some Lf
    | Sm u => Some (Sm u)
    | Fk Lf y => Some (Fk Lf y)
    | Fk (Fk f0 f1) y =>
        match tmix_chk n' f1, tmix_chk n' y with
        | Some f1', Some y' =>
            if typedb ('triage[f0,f1',y']) && tri_left_ok f0 f1 f1'
            then Some ('triage[f0,f1',y']) else None
        | _, _ => None
        end
    | Fk (Sm g) f =>
        match tmix_chk n' g, tmix_chk n' f with
        | Some g', Some f' =>
            let w := match g' with
                     | Fk Lf a =>
                         match f' with
                         | Fk Lf b =>
                             if combination_eq_dec a self_apply then Some ('S2[g',f'])
                             else match ev (a @ b) with Some c => Some ('K1 c) | None => None end
                         | _ => if combination_eq_dec f' 'I then tmix_chk n' a else Some ('S2[g',f'])
                         end
                     | _ => Some ('S2[g',f'])
                     end in
            match w with
            | Some w => if (if combination_eq_dec w ('S2[g',f']) then keeps_unreserved v w else true)
                        then Some w else None
            | None => None
            end
        | _, _ => None
        end
    end
  end.

Theorem tmix_chk_sound : forall n v w, tmix_chk n v = Some w -> TMIX O v w.
Proof using ev_sound.
  induction n as [|n IH]; intros v w H; [discriminate|].
  destruct v as [|u|[|g|f0 f1] y]; cbn [tmix_chk] in H.
  - inversion H; subst; constructor.
  - inversion H; subst; constructor.
  - inversion H; subst; constructor.
  - destruct (tmix_chk n g) as [g'|] eqn:Eg; [|discriminate].
    destruct (tmix_chk n y) as [f'|] eqn:Ef; [|discriminate].
    set (w0 := match g' with
               | Fk Lf a =>
                   match f' with
                   | Fk Lf b =>
                       if combination_eq_dec a self_apply then Some ('S2[g',f'])
                       else match ev (a @ b) with Some c => Some ('K1 c) | None => None end
                   | _ => if combination_eq_dec f' 'I then tmix_chk n a else Some ('S2[g',f'])
                   end
               | _ => Some ('S2[g',f'])
               end) in H.
    destruct w0 as [w1|] eqn:Ew; [|discriminate].
    destruct (if combination_eq_dec w1 ('S2[g',f']) then keeps_unreserved ('S2[g,y]) w1 else true) eqn:Ek; [|discriminate].
    inversion H; subst w1.
    apply T_S with g' f'; [exact (IH _ _ Eg)|exact (IH _ _ Ef)| |].
    2: { intros Hr Ew2; destruct (combination_eq_dec w ('S2[g',f'])) as [_|n0]; [|contradiction].
         exact (keeps_unreserved_sound _ _ Ek Hr). }
    subst w0. destruct g' as [|x|[|x|x1 x2] a].
    + inversion Ew; subst; apply TS_no; reflexivity.
    + inversion Ew; subst; apply TS_no; reflexivity.
    + destruct f' as [|z|[|z|z1 z2] b].
      * destruct (combination_eq_dec Lf 'I) as [E|_]; [discriminate|].
        inversion Ew; subst; apply TS_other; [reflexivity|discriminate].
      * destruct (combination_eq_dec (Sm z) 'I) as [E|_]; [discriminate|].
        inversion Ew; subst; apply TS_other; [reflexivity|discriminate].
      * destruct (combination_eq_dec a self_apply) as [->|Ha].
        -- inversion Ew; subst; apply TS_fix.
        -- destruct (ev (a @ b)) as [c|] eqn:Er; [|discriminate].
           inversion Ew; subst; apply TS_redex; [exact Ha|exact (ev_sound _ _ Er)].
      * destruct (combination_eq_dec ('S2[z,b]) 'I) as [E|Hn].
        -- rewrite E in *; apply TS_eta, (IH _ _ Ew).
        -- inversion Ew; subst; apply TS_other; [reflexivity|exact Hn].
      * destruct (combination_eq_dec (Fk (Fk z1 z2) b) 'I) as [E|_]; [discriminate|].
        inversion Ew; subst; apply TS_other; [reflexivity|discriminate].
    + inversion Ew; subst; apply TS_no; reflexivity.
    + inversion Ew; subst; apply TS_no; reflexivity.
  - destruct (tmix_chk n f1) as [f1'|] eqn:E1; [|discriminate].
    destruct (tmix_chk n y) as [y'|] eqn:Ey; [|discriminate].
    destruct (typedb ('triage[f0,f1',y'])) eqn:Et; [|discriminate].
    destruct (tri_left_ok f0 f1 f1') eqn:Ek; [|discriminate].
    inversion H; subst.
    apply T_tri; [exact (IH _ _ E1)|exact (IH _ _ Ey)|exact (typedb_sound _ Et)|exact (tri_left_ok_sound _ _ _ Ek)].
Qed.
End Checker.

(** The two restricted rewrites are refused by the checker. *)
Example chk_refuses_label : tmix_chk PO (runp 40) 20 ex_label = None. Proof. vm_compute; reflexivity. Qed.
Example chk_refuses_branch : tmix_chk PO (runp 40) 20 ex_branch = None. Proof. vm_compute; reflexivity. Qed.
Example chk_refuses_tri : tmix_chk PO (runp 40) 20 ex_tri = None. Proof. vm_compute; reflexivity. Qed.

(** A head with a typed static application: [wait[K,K]] becomes [K1 K]. *)
Example chk_wait : tmix_chk PO (runp 40) 20 ex_wait = Some ('K1 'K). Proof. vm_compute; reflexivity. Qed.

(** ** An expression over Nat, typed by the theorem *)

(** The head [wait[succ_fn, zero]] holds the static application
    [succ_fn @ zero]; [mixe] replaces it by its value, the numeral one.
    The typing of the result follows from [mixe_typed_PO]. *)
Definition ex_nat : Combination := 'wait[succ_fn, zero] @ (zero '* 'I).

Example ex_nat_typed : infer_expression PO @ ex_nat ==> Sm Nat. Proof. by_runK. Qed.
Example ex_nat_mixe : mixe @ ex_nat ==> (succ zero @ (zero '* 'I)). Proof. by_runK. Qed.
Example ex_nat_heads : heads_tmix PO ex_nat.
Proof.
  cbn. split; [|exact I]. exists (succ zero).
  apply (tmix_chk_sound PO (runp 40) (runp_sound 40) 20). vm_compute; reflexivity.
Qed.

Theorem ex_nat_mixed_typed : infer_expression PO @ (succ zero @ (zero '* 'I)) ==> Sm Nat.
Proof. exact (mixe_typed_PO ex_nat _ Nat ex_nat_typed ex_nat_heads ex_nat_mixe). Qed.
