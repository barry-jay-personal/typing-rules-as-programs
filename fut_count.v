(** * Futamura probe 1: a counting evaluator, for measurements only.

    [runc d e] follows [runp d e] rule for rule and also returns the number
    of rule instances in the evaluation derivation (each case of
    [run_layer] counts one).  [runc_sound] shows that a computed value is
    the value of [e]; the count is a measurement, not a theorem. *)

From Stdlib Require Import NArith.
From BigStep Require Import tree typing.

Definition run_layerc (F : Combination -> option (Combination * N)) (e : Combination) : option (Combination * N) :=
  match e with
  | Sm v => Some (v, 1%N)
  | Fk (Fk e11 e12) e2 =>
      match F (Fk e11 e12) with
      | Some (v1, n1) => match F (Fk (Sm v1) e2) with Some (v, n2) => Some (v, (1 + n1 + n2)%N) | None => None end
      | None => None end
  | Fk (Sm v1) (Fk e21 e22) =>
      match F (Fk e21 e22) with
      | Some (v2, n1) => match F (Fk (Sm v1) (Sm v2)) with Some (v, n2) => Some (v, (1 + n1 + n2)%N) | None => None end
      | None => None end
  | Fk (Sm Lf) (Sm v2) => Some (Sm v2, 1%N)
  | Fk (Sm (Sm v1)) (Sm v2) => Some (Fk v1 v2, 1%N)
  | Fk (Sm (Fk Lf v1)) (Sm _) => Some (v1, 1%N)
  | Fk (Sm (Fk (Sm g) f)) (Sm v2) =>
      match F (Fk (Fk (Sm g) (Sm v2)) (Fk (Sm f) (Sm v2))) with Some (v, n) => Some (v, (1 + n)%N) | None => None end
  | Fk (Sm (Fk (Fk f0 _) _)) (Sm Lf) => Some (f0, 1%N)
  | Fk (Sm (Fk (Fk _ f1) _)) (Sm (Sm v2)) =>
      match F (Fk (Sm f1) (Sm v2)) with Some (v, n) => Some (v, (1 + n)%N) | None => None end
  | Fk (Sm (Fk (Fk _ _ ) f2)) (Sm (Fk v21 v22)) =>
      match F (Fk (Fk (Sm f2) (Sm v21)) (Sm v22)) with Some (v, n) => Some (v, (1 + n)%N) | None => None end
  | _ => None
  end.

Fixpoint runGc (d : nat) (F : Combination -> option (Combination * N)) : Combination -> option (Combination * N) :=
  match d with 0 => run_layerc F | S d' => runGc d' (fun e => runGc d' F e) end.

Definition runc (d : nat) : Combination -> option (Combination * N) := runGc d (fun _ => None).

(** The number of steps of [e], when it evaluates within the budget. *)
Definition steps_of (e : Combination) : option N :=
  match runc 40 e with Some (_, n) => Some n | None => None end.

Definition runc_ok (F : Combination -> option (Combination * N)) : Prop :=
  forall e v n, F e = Some (v, n) -> e ==> v.

Lemma run_layerc_ok : forall F, runc_ok F -> runc_ok (run_layerc F).
Proof.
  intros F IH e v n H; unfold run_layerc in H.
  repeat match goal with
         | H : context [match F ?e with _ => _ end] |- _ =>
             let E := fresh "E" in destruct (F e) as [[? ?]|] eqn:E; [|discriminate]
         | H : context [match ?x with _ => _ end] |- _ =>
             lazymatch x with F _ => fail | _ => lazymatch type of x with Combination => destruct x end end
         end;
    try discriminate;
    injection H; intros; subst; first [solve [constructor] | econstructor; eapply IH; eassumption].
Qed.

Lemma runGc_ok : forall d F, runc_ok F -> runc_ok (runGc d F).
Proof.
  induction d as [|d IH]; intros F HF; cbn; [apply run_layerc_ok, HF|].
  apply IH; intros e v n H; exact (IH F HF e v n H).
Qed.

Theorem runc_sound : forall d e v n, runc d e = Some (v, n) -> e ==> v.
Proof. intros d; apply runGc_ok; intros e v n H; discriminate. Qed.
