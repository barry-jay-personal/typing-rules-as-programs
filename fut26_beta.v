(** Probe 26b (Barry 2026-11-25: "The problem is that M1 @ m needs to be optimised (statically).")
    Static reduction of a branch applied to a fresh variable, by the evaluation rules of I, K1, S2:
      st (I @ m) = m,  st (K1[y] @ m) = y,  st (S2[f,g] @ m) = st (f @ m) @ st (g @ m),  else M @ m. *)
From Stdlib Require Import String List Bool.
From BigStep Require Import tree typing functions fut5_mix fut5_power fut11_walk fut12_power fut21_pe fut24_stage fut25_lams.
Open Scope string_scope.

(** Static reduction, structurally recursive: each call is on a proper subterm, and the
    application it builds is not reduced again, so it terminates. *)
Fixpoint st (t m : Sexp) {struct t} : Sexp :=
  match t with
  | SApp (SApp (SVal Lf) (SApp (SVal Lf) (SVal (Sm Lf)))) (SVal (Sm Lf)) => m
  | SApp (SVal (Sm Lf)) y => y
  | SApp (SApp (SVal Lf) (SApp (SVal Lf) g)) h => SApp (st g m) (st h m)
  | _ => SApp t m
  end.

Fixpoint lams3 (fuel : nat) (x : string) (s : Sexp) : Sexp :=
  match fuel with 0 => s | S f =>
  match s with
  | SRef y => if String.eqb x y then Is else K1s (SRef y)
  | SVal c => K1s (SVal c)
  | SLam _ _ => s
  | SMatch n e0 m e1 a b e2 => lams3 f x (SApp (trs e0 (lams3 f m e1) (lams3 f a (lams3 f b e2))) n)
  | SApp p q =>
      let P := lams3 f x p in let Q := lams3 f x q in
      match isK1 P, isK1 Q with
      | Some p', Some q' => K1s (SApp p' q')
      | Some p', None => if isI Q then p' else S2s P Q
      | None, _ =>
          match p with
          | SApp (SApp (SVal Lf) (SApp (SApp (SVal Lf) M0) M1)) M2 =>
              if occ x q then S2s P Q
              else SApp (trs (lams3 f x M0)
                             (lams3 f "#m" (lams3 f x (st M1 (SRef "#m"))))
                             (lams3 f "#a" (lams3 f "#b" (lams3 f x (st (st M2 (SRef "#a")) (SRef "#b")))))) q
          | _ => S2s P Q
          end
      end
  end end.

Fixpoint norm3 (fuel : nat) (s : Sexp) : Sexp :=
  match s with
  | SLam x e => lams3 fuel x (norm3 fuel e)
  | SApp p q => SApp (norm3 fuel p) (norm3 fuel q)
  | SMatch n e0 m e1 a b e2 => SApp (trs (norm3 fuel e0) (lams3 fuel m (norm3 fuel e1)) (lams3 fuel a (lams3 fuel b (norm3 fuel e2)))) (norm3 fuel n)
  | _ => s
  end.
Definition scomp3 (s : Sexp) : Term := toTerm 200 (norm3 200 s).
Definition power3_b := Eval vm_compute in to_tree (scomp3 power_src).
Definition power3 := Z power3_b.
Definition upower3_b := Eval vm_compute in to_tree (scomp3 upower_src).
Definition upower3 := Z upower3_b.
Ltac by_run26 := apply (runp_sound 60); vm_compute; reflexivity.
(** Same trees as fut24_stage.v / fut25_lams.v, so every theorem about powerS, upowerS applies. *)
Theorem scomp3_power : power3_b = powerS_b. Proof. vm_compute; reflexivity. Qed.
Theorem scomp3_upower : upower3_b = upowerS_b. Proof. vm_compute; reflexivity. Qed.
Theorem cpe_branch_statrec_power3 : cpe (branch_statrec R_mix3) @ power3 @r unum 3 ==> residual. Proof. by_run26. Qed.
Theorem pe_branch_statrec_upower3 : pe (branch_statrec R_mix3) @ upower3 @r unum 3 ==> residual. Proof. by_run26. Qed.
