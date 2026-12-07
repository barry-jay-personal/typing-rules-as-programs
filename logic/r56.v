(** * r56 (2026-12-03): the search of r51 with the case split of r53.
    After joining and generalising, and before induction, the search tries
    a case split when the normal form of the left side is a recursion on
    some term c: the zero branch with c replaced by 0, and the successor
    branch, are subgoals.  Output is checked by chk4. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree.
From Reflect Require Import r28 r42 r45 r48 r51 r53.

Definition viaC4 (A B N C : Combination) : Combination :=
  match chk4 C with
  | Some (Fk (Fk L R) _) => cTrans (joinC A L N) (cTrans C (joinC R B N))
  | _ => Lf
  end.

Fixpoint prv4 (d : nat) (A B N : Combination) {struct d} : option Combination :=
  if ceqT (nf A) (nf B) then Some (joinC A B N) else
  match d with
  | 0 => None
  | S d =>
    let gen : option Combination :=
      match common (nf A) (nf B) with
      | [] => None
      | s :: _ =>
        let v := proj (natOf N) in
        match prv4 d (rep s v (nf A)) (rep s v (nf B)) (Sm N) with
        | Some c => Some (viaC4 A B N (cInst c (extT (natOf N) s) N))
        | None => None
        end
      end in
    let cases : option Combination :=
      let A' := nf A in let B' := nf B in
      match A' with
      | Fk (Fk (Fk (Fk G H) (Sm w)) (Fk c ps)) Lf =>
        let Hd := Fk (Fk G H) (Sm w) in
        match N with
        | Fk _ _ => None
        | _ =>
          match prv4 d (cpT G (replTs c ps)) (replT c B') N with
          | None => None
          | Some c0 =>
            match prv4 d (cpT H (Fk (pcT c) (Fk (cpT Hd (Fk (pcT c) ps)) ps))) B' N with
            | None => None
            | Some c1 => Some (cTrans (joinC A A' N) (cTrans (cCases c0 c1 A' B') (joinC B' B N)))
            end
          end
        end
      | _ => None
      end in
    match gen with Some c => Some c | None =>
    match cases with Some c => Some c | None =>
    match N with
    | Sm K =>
      let ps := prsTt (tg 1) K in
      let ind (A B : Combination) : option Combination :=
        firstSome (fun tmpl : bool =>
          let T := if tmpl then A else B in
          let O := if tmpl then B else A in
          let G := cpT T (Fk Lf (prsTt (tg 0) K)) in
          let H := abs (nf T) (nf (cpT T (Fk SP0 ps))) in
          match prv4 d (cpT O (Fk Lf ps)) (cpT G ps) N with
          | None => None
          | Some cb =>
            match prv4 d (cpT O (Fk SP0 ps)) (cpT H (Fk P0 (Fk O ps))) N with
            | None => None
            | Some cs =>
              let cT := indC T G H ps K in
              let cO := cInd cb cs O G H ps in
              Some (if tmpl then cTrans cT (cSym cO) else cTrans cO (cSym cT))
            end
          end) [true; false] in
      firstSome (fun i =>
        if i =? 0 then ind A B else
        let sg := swT i (natOf N) in
        match ind (nf (cpT A sg)) (nf (cpT B sg)) with
        | Some c => Some (viaC4 A B N (cInst c sg N))
        | None => None
        end) (seq 0 (natOf N))
    | _ => None
    end end end
  end.


Definition search4 (d : nat) (A B N : Combination) : Combination :=
  match prv4 d A B N with Some c => c | None => Lf end.

(** ** Found by the search, checked by chk4 *)
Definition s_impadd := search4 3 (impT P0 (impT Pr1 (add P0 Pr1))) Lf N2.     (** a = 0 ==> b = 0 ==> a + b = 0 *)
Lemma s_impadd_ok : chk4 s_impadd = Some (Fk (Fk (impT P0 (impT Pr1 (add P0 Pr1))) Lf) N2).
Proof. vm_compute. reflexivity. Qed.

Definition s_leadd0 := search4 3 (leT P0 (add P0 Pr1)) Lf N2.                 (** a <= a + b *)
Lemma s_leadd0_ok : chk4 s_leadd0 = Some (Fk (Fk (leT P0 (add P0 Pr1)) Lf) N2).
Proof. vm_compute. reflexivity. Qed.

Definition SPr1' : Combination := cpT (Sm Lf) (Fk Pr1 Lf).
Definition s_lesucc := search4 4 (impT (leT P0 Pr1) (leT P0 SPr1')) Lf N2.    (** a <= b ==> a <= b + 1 *)
Lemma s_lesucc_ok : chk4 s_lesucc = Some (Fk (Fk (impT (leT P0 Pr1) (leT P0 SPr1')) Lf) N2).
Proof. vm_compute. reflexivity. Qed.

(** Read on numbers: a <= b implies a <= b + 1, by a certificate the search writes. *)
Theorem le_succ_by_search : holdsN N2 (impT (leT P0 Pr1) (leT P0 SPr1')) Lf.
Proof. exact (chk4_sound _ _ _ _ s_lesucc_ok). Qed.
Print Assumptions le_succ_by_search.

(** Not found within depth 5: x <= x, a = 0 ==> a + b <= b, a <= b ==> a <= b + c.
    Each needs a lemma such as ((y+1) - x) - 1 = y - x, whose proof
    generalises one occurrence of a variable; the search generalises only
    recursive subterms common to both sides. *)
