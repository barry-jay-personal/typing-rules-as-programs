(** * r57 (2026-12-03): a lemma library for the search.
    A library entry is a certificate C (checked once by chk4) proving L = R at
    a numeral arity.  The search uses it as a rewrite L -> R: a subterm that
    matches L under a substitution s is replaced by R s, certified by the
    instance rule (tag 8) with the tuple s, and congruence carries the step
    into context.  Normalisation alternates law steps with lemma rewrites.
    Lemmas are stated by the user and proved by the search itself. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
From BigStep Require Import tree.
From Reflect Require Import r28 r42 r45 r48 r51 r53 r56.

Fixpoint lookupS (i : nat) (s : list (nat * Combination)) : option Combination :=
  match s with [] => None | (j, u) :: s => if i =? j then Some u else lookupS i s end.

(** Match a pattern (projections are its variables) against a term. *)
Fixpoint mtch (p t : Combination) (s : list (nat * Combination)) {struct p} : option (list (nat * Combination)) :=
  match p with
  | Sm (Sm k) =>
      let i := natOf k in
      match lookupS i s with Some u => if ceqT u t then Some s else None | None => Some ((i, t) :: s) end
  | Fk (Fk H T) Lf =>
      match t with
      | Fk (Fk H2 T2) Lf =>
          if ceqT H H2 then
            (fix ms (T T2 : Combination) (s : list (nat * Combination)) {struct T} : option (list (nat * Combination)) :=
               match T, T2 with
               | Fk a T', Fk b T2' => match mtch a b s with Some s' => ms T' T2' s' | None => None end
               | Lf, Lf => Some s
               | _, _ => None
               end) T T2 s
          else None
      | _ => None
      end
  | _ => if ceqT p t then Some s else None
  end.

(** A library entry: certificate, left side, right side, arity. *)
Definition entry : Type := (Combination * Combination * Combination * Combination)%type.
Definition mkLib (cs : list Combination) : list entry :=
  flat_map (fun c => match chk4 c with Some (Fk (Fk L R) N) => [(c, L, R, N)] | _ => [] end) cs.

Fixpoint reflsT (T N : Combination) : Combination :=
  match T with Fk a T2 => Fk (cRefl a N) (reflsT T2 N) | _ => Lf end.

(** One rewrite at the top of t, at arity N. *)
Definition top (lib : list entry) (N t : Combination) : option (Combination * Combination) :=
  (fix go (l : list entry) : option (Combination * Combination) :=
     match l with
     | [] => None
     | (C, L, R, NL) :: l =>
       match NL with
       | Fk _ _ => go l
       | _ =>
         match mtch L t [] with
         | Some s =>
           let Ts := tupT (map (fun i => match lookupS i s with Some u => u | None => Lf end) (seq 0 (natOf NL))) in
           if ceqT (nf (cpT L Ts)) t then
             let R' := nf (cpT R Ts) in
             Some (R', cTrans (joinC t (cpT L Ts) N) (cTrans (cInst C Ts N) (joinC (cpT R Ts) R' N)))
           else go l
         | None => go l
         end
       end
     end) lib.

(** One rewrite somewhere in t, outermost first. *)
Fixpoint rw1 (lib : list entry) (N t : Combination) {struct t} : option (Combination * Combination) :=
  match top lib N t with
  | Some r => Some r
  | None =>
    match t with
    | Fk (Fk H T) Lf =>
      let fix rws (T : Combination) : option (Combination * Combination) :=
        match T with
        | Fk a T2 =>
          match rw1 lib N a with
          | Some (a', ca) => Some (Fk a' T2, Fk ca (reflsT T2 N))
          | None => match rws T2 with Some (T2', cs) => Some (Fk a T2', Fk (cRefl a N) cs) | None => None end
          end
        | _ => None
        end in
      match rws T with Some (T', Cs) => Some (cpT H T', cCongT H Cs N) | None => None end
    | _ => None
    end
  end.

(** Normalise with laws and lemmas: (normal form, certificate at N). *)
Fixpoint nfL (k : nat) (lib : list entry) (N A : Combination) : Combination * Combination :=
  let (A1, c1) := nrm fuel A in
  let c1' := cWeak c1 N in
  match k with
  | 0 => (A1, c1')
  | S k =>
    match rw1 lib N A1 with
    | None => (A1, c1')
    | Some (A2, c2) => let (A3, c3) := nfL k lib N A2 in (A3, cTrans c1' (cTrans c2 c3))
    end
  end.

Definition rwk : nat := 30.
Definition nfl lib N A := nfL rwk lib N A.
Definition joinL (lib : list entry) (A B N : Combination) : option Combination :=
  let (A', cA) := nfl lib N A in let (B', cB) := nfl lib N B in
  if ceqT A' B' then Some (cTrans cA (cSym cB)) else None.

Definition obind {X Y : Type} (o : option X) (f : X -> option Y) : option Y :=
  match o with Some x => f x | None => None end.

(** The search of r56, with every join and normal form taken through the library. *)
Fixpoint prvL (d : nat) (lib : list entry) (A B N : Combination) {struct d} : option Combination :=
  match joinL lib A B N with
  | Some c => Some c
  | None =>
  match d with
  | 0 => None
  | S d =>
    let (A', cA) := nfl lib N A in
    let (B', cB) := nfl lib N B in
    (** A = B from A' = B' *)
    let wrap (c : Combination) : Combination := cTrans cA (cTrans c (cSym cB)) in
    let gen : option Combination :=
      match common A' B' with
      | [] => None
      | s :: _ =>
        let n := natOf N in let v := proj n in
        let A2 := rep s v A' in let B2 := rep s v B' in
        obind (prvL d lib A2 B2 (Sm N)) (fun c =>
        obind (joinL lib A' (cpT A2 (extT n s)) N) (fun j1 =>
        obind (joinL lib (cpT B2 (extT n s)) B' N) (fun j2 =>
        Some (wrap (cTrans j1 (cTrans (cInst c (extT n s) N) j2))))))
      end in
    let cases : option Combination :=
      match A' with
      | Fk (Fk (Fk (Fk G H) (Sm w)) (Fk c ps)) Lf =>
        let Hd := Fk (Fk G H) (Sm w) in
        match N with
        | Fk _ _ => None
        | _ =>
          obind (prvL d lib (cpT G (replTs c ps)) (replT c B') N) (fun c0 =>
          obind (prvL d lib (cpT H (Fk (pcT c) (Fk (cpT Hd (Fk (pcT c) ps)) ps))) B' N) (fun c1 =>
          Some (wrap (cCases c0 c1 A' B'))))
        end
      | _ => None
      end in
    let ind : option Combination :=
      match N with
      | Sm K =>
        let ps := prsTt (tg 1) K in
        (** induction on argument 0 for A0 = B0 *)
        let ind0 (A0 B0 : Combination) : option Combination :=
          firstSome (fun tmpl : bool =>
            let T := if tmpl then A0 else B0 in
            let O := if tmpl then B0 else A0 in
            let G := cpT T (Fk Lf (prsTt (tg 0) K)) in
            let H := abs (fst (nfl lib N T)) (fst (nfl lib N (cpT T (Fk SP0 ps)))) in
            obind (joinL lib (cpT T (Fk Lf ps)) (cpT G ps) N) (fun tb =>
            obind (joinL lib (cpT T (Fk SP0 ps)) (cpT H (Fk P0 (Fk T ps))) N) (fun ts =>
            obind (prvL d lib (cpT O (Fk Lf ps)) (cpT G ps) N) (fun ob =>
            obind (prvL d lib (cpT O (Fk SP0 ps)) (cpT H (Fk P0 (Fk O ps))) N) (fun os =>
            let cT := cInd tb ts T G H ps in
            let cO := cInd ob os O G H ps in
            Some (if tmpl then cTrans cT (cSym cO) else cTrans cO (cSym cT))))))) [true; false] in
        firstSome (fun i =>
          if i =? 0 then obind (ind0 A' B') (fun c => Some (wrap c)) else
          let sg := swT i (natOf N) in
          let As := fst (nfl lib N (cpT A' sg)) in
          let Bs := fst (nfl lib N (cpT B' sg)) in
          obind (ind0 As Bs) (fun c =>
          obind (joinL lib A' (cpT As sg) N) (fun j1 =>
          obind (joinL lib (cpT Bs sg) B' N) (fun j2 =>
          Some (wrap (cTrans j1 (cTrans (cInst c sg N) j2))))))) (seq 0 (natOf N))
      | _ => None
      end in
    match gen with Some c => Some c | None =>
    match cases with Some c => Some c | None => ind end end
  end
  end.

Definition searchL (d : nat) (lib : list entry) (A B N : Combination) : Combination :=
  match prvL d lib A B N with Some c => c | None => Lf end.
Definition ok4' (c : Combination) : bool := match chk4 c with Some _ => true | None => false end.

(** ** The library: r33's three lemmas about truncated subtraction, each
    proved by the search with an empty library. *)
Definition L_ms := searchL 4 [] (pcT (mon P0 (cpT (Sm Lf) (Fk Pr1 Lf)))) (mon P0 Pr1) N2.  (** ((y+1) - x) - 1 = y - x *)
Definition L_m0 := searchL 4 [] (mon P0 Lf) Lf N1.                                         (** 0 - x = 0 *)
Definition L_ma := searchL 5 [] (mon (add P0 Pr1) Pr2) (mon Pr1 (mon P0 Pr2)) N3.          (** z - (x+y) = (z-x) - y *)
Lemma L_ms_ok : chk4 L_ms = Some (Fk (Fk (pcT (mon P0 (cpT (Sm Lf) (Fk Pr1 Lf)))) (mon P0 Pr1)) N2).
Proof. vm_compute. reflexivity. Qed.
Lemma L_m0_ok : chk4 L_m0 = Some (Fk (Fk (mon P0 Lf) Lf) N1). Proof. vm_compute. reflexivity. Qed.
Lemma L_ma_ok' : chk4 L_ma = Some (Fk (Fk (mon (add P0 Pr1) Pr2) (mon Pr1 (mon P0 Pr2))) N3).
Proof. vm_compute. reflexivity. Qed.

Definition LIB : list entry := mkLib [L_ms; L_m0; L_ma].

(** ** With the library, the search finds what r56 did not. *)
Definition s_lerefl := searchL 3 LIB (leT P0 P0) Lf N1.                                   (** x <= x *)
Lemma s_lerefl_ok : chk4 s_lerefl = Some (Fk (Fk (leT P0 P0) Lf) N1). Proof. vm_compute. reflexivity. Qed.

Definition s_zle := searchL 3 LIB (impT P0 (leT (add P0 Pr1) Pr1)) Lf N2.                  (** a = 0 ==> a + b <= b *)
Lemma s_zle_ok : chk4 s_zle = Some (Fk (Fk (impT P0 (leT (add P0 Pr1) Pr1)) Lf) N2). Proof. vm_compute. reflexivity. Qed.

Definition s_leadd := searchL 3 LIB (impT (leT P0 Pr1) (leT P0 (add Pr1 Pr2))) Lf N3.      (** a <= b ==> a <= b + c *)
Lemma s_leadd_ok : chk4 s_leadd = Some (Fk (Fk (impT (leT P0 Pr1) (leT P0 (add Pr1 Pr2))) Lf) N3).
Proof. vm_compute. reflexivity. Qed.

Definition s_lemono := searchL 3 LIB (leT (add P0 Pr1) (add P0 (add Pr1 Pr2))) Lf N3.      (** a + b <= a + (b + c) *)
Lemma s_lemono_ok : chk4 s_lemono = Some (Fk (Fk (leT (add P0 Pr1) (add P0 (add Pr1 Pr2))) Lf) N3).
Proof. vm_compute. reflexivity. Qed.

(** Read on numbers: a <= b implies a <= b + c, by a certificate the search
    writes, using lemmas that the search proved. *)
Theorem le_add_by_search : holdsN N3 (impT (leT P0 Pr1) (leT P0 (add Pr1 Pr2))) Lf.
Proof. exact (chk4_sound _ _ _ _ s_leadd_ok). Qed.
Print Assumptions le_add_by_search.

(** Not found within depth 4: transitivity, a <= b ==> b <= c ==> a <= c. *)
Eval vm_compute in (csz s_lerefl, csz s_leadd, csz s_lemono).
