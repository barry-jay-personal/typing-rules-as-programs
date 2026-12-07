(** * r51 (2026-12-03): a search that emits tree certificates.
    prv d A B N looks for a certificate of A = B at the numeral arity N:
    - if A and B have the same normal form, join them;
    - otherwise, for each argument i, move i to position 0 (an instance
      by a swap tuple), and prove by induction on argument 0: one side is
      the template, giving the recursion (G, H) with the recursive call
      abstracted; the other side's base and step are subgoals, searched
      to depth d - 1.
    The search is untrusted: its output is checked by chk3. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree.
From Reflect Require Import r28 r42 r45 r48.

Definition nf (A : Combination) : Combination := fst (nrm fuel A).
Definition proj (k : nat) : Combination := Sm (Sm (tg k)).
Fixpoint tupT (l : list Combination) : Combination := match l with [] => Lf | a :: l => Fk a (tupT l) end.
Definition swT (i n : nat) : Combination :=
  tupT (map (fun j => proj (if j =? 0 then i else if j =? i then 0 else j)) (seq 0 n)).

(** Read a term at (x, ys) as a term at (x, r, ys), replacing the target
    (the recursive call) by r. *)
Fixpoint abs (tgt t : Combination) : Combination :=
  if ceqT t tgt then Pr1 else
  match t with
  | Sm (Sm Lf) => P0
  | Sm (Sm n) => Sm (Sm (Sm n))
  | Fk (Fk H T) Lf =>
      let fix abss (T : Combination) : Combination :=
        match T with Fk a T2 => Fk (abs tgt a) (abss T2) | _ => T end in
      cpT H (abss T)
  | _ => t
  end.

(** ** Generalisation: stuck recursive applications common to both sides. *)
Definition isRecApp (t : Combination) : bool :=
  match t with Fk (Fk (Fk (Fk _ _) (Sm _)) _) Lf => true | _ => false end.
Fixpoint subs (t : Combination) : list Combination :=
  (if isRecApp t then [t] else []) ++
  match t with
  | Fk (Fk H T) Lf =>
      let fix subss (T : Combination) : list Combination :=
        match T with Fk a T2 => subs a ++ subss T2 | _ => [] end in
      subss T
  | _ => []
  end.
Fixpoint rep (s v t : Combination) : Combination :=
  if ceqT t s then v else
  match t with
  | Fk (Fk H T) Lf =>
      let fix reps (T : Combination) : Combination :=
        match T with Fk a T2 => Fk (rep s v a) (reps T2) | _ => T end in
      cpT H (reps T)
  | _ => t
  end.
Definition common (A B : Combination) : list Combination :=
  filter (fun s => existsb (ceqT s) (subs B)) (subs A).
(** the tuple (P0, ..., P(n-1), s) *)
Definition extT (n : nat) (s : Combination) : Combination := tupT (map proj (seq 0 n) ++ [s]).

Fixpoint firstSome {X : Type} (f : X -> option Combination) (l : list X) : option Combination :=
  match l with [] => None | x :: l => match f x with Some c => Some c | None => firstSome f l end end.

Fixpoint prv (d : nat) (A B N : Combination) {struct d} : option Combination :=
  if ceqT (nf A) (nf B) then Some (joinC A B N) else
  match d with
  | 0 => None
  | S d =>
    let gen : option Combination :=
      match common (nf A) (nf B) with
      | [] => None
      | s :: _ =>
        let v := proj (natOf N) in
        match prv d (rep s v (nf A)) (rep s v (nf B)) (Sm N) with
        | Some c => Some (viaC A B N (cInst c (extT (natOf N) s) N))
        | None => None
        end
      end in
    match gen with Some c => Some c | None =>
    match N with
    | Sm K =>
      let ps := prsTt (tg 1) K in
      let ind (A B : Combination) : option Combination :=
        firstSome (fun tmpl : bool =>
          let T := if tmpl then A else B in
          let O := if tmpl then B else A in
          let G := cpT T (Fk Lf (prsTt (tg 0) K)) in
          let H := abs (nf T) (nf (cpT T (Fk SP0 ps))) in
          match prv d (cpT O (Fk Lf ps)) (cpT G ps) N with
          | None => None
          | Some cb =>
            match prv d (cpT O (Fk SP0 ps)) (cpT H (Fk P0 (Fk O ps))) N with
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
        | Some c => Some (viaC A B N (cInst c sg N))
        | None => None
        end) (seq 0 (natOf N))
    | _ => None
    end end
  end.

Definition search (d : nat) (A B N : Combination) : Combination :=
  match prv d A B N with Some c => c | None => Lf end.

(** ** Tests *)
Definition N3 : Combination := Sm N2.
Definition Pr2 : Combination := proj 2.
Definition add (a b : Combination) : Combination := cpT addR (Fk a (Fk b Lf)).

Definition s_xplus0 := search 3 (cpT addR (Fk P0 psZ)) P0 N1.
Lemma s_xplus0_ok : chk3 s_xplus0 = Some (Fk (Fk (cpT addR (Fk P0 psZ)) P0) N1). Proof. vm_compute. reflexivity. Qed.

Definition s_comm := search 3 (add Pr1 P0) (add P0 Pr1) N2.
Lemma s_comm_ok : chk3 s_comm = Some (Fk (Fk (add Pr1 P0) (add P0 Pr1)) N2). Proof. vm_compute. reflexivity. Qed.

Definition s_assoc := search 3 (add (add P0 Pr1) Pr2) (add P0 (add Pr1 Pr2)) N3.
Lemma s_assoc_ok : chk3 s_assoc = Some (Fk (Fk (add (add P0 Pr1) Pr2) (add P0 (add Pr1 Pr2))) N3). Proof. vm_compute. reflexivity. Qed.

Definition mulR : Combination := rcT Lf (add Pr2 Pr1).
Definition mul (a b : Combination) : Combination := cpT mulR (Fk a (Fk b Lf)).

Definition s_distrib := search 5 (mul (add P0 Pr1) Pr2) (add (mul P0 Pr2) (mul Pr1 Pr2)) N3.
Lemma s_distrib_ok : chk3 s_distrib = Some (Fk (Fk (mul (add P0 Pr1) Pr2) (add (mul P0 Pr2) (mul Pr1 Pr2))) N3).
Proof. vm_compute. reflexivity. Qed.

Definition s_mulcomm := search 6 (mul Pr1 P0) (mul P0 Pr1) N2.
Lemma s_mulcomm_ok : chk3 s_mulcomm = Some (Fk (Fk (mul Pr1 P0) (mul P0 Pr1)) N2).
Proof. vm_compute. reflexivity. Qed.

(** Read on numbers: y * x = x * y. *)
Theorem mulcomm_by_search : holdsN N2 (mul Pr1 P0) (mul P0 Pr1).
Proof. exact (chk3_sound _ _ _ _ s_mulcomm_ok). Qed.
Print Assumptions mulcomm_by_search.

(** How large the found certificates are. *)
Eval vm_compute in (csz s_comm, csz s_assoc, csz s_distrib, csz s_mulcomm).
