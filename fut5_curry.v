(** * Futamura probe 5, part B: curry as a program.

    A recursive function on Church pairs is a fixpoint [Z b] whose body
    [b] takes the recursion variable [r] to [S2[I, K1 h]], that is,
    [\p. p h] with [h] curried in the two components of [p].  Its curried
    version is the fixpoint of

      cbody b = \r. curried (b @ S2[I, K1 r])

    where [S2[I,K1 r] = \p. p r] is the uncurry form of [r] and
    [curried (S2[I,K1 h]) = h] is read by a triage ([get_h]).  The program
    [curry] reads [b] off [Z b] with [read_Z] and builds [Z (cbody b)]. *)

From Stdlib Require Import String List.
From BigStep Require Import tree typing functions.
Open Scope string_scope.
Set Default Proof Using "Type".

(** [get_h @ S2[I, K1 h] = h]. *)
Definition get_h : Combination := Eval cbv in
  'triage[Lf, Lf, to_tree (star "x" (star "y" (Ref "y" @@ Val Lf)))].

Lemma get_h_eval : forall h, get_h @ ('S2['I, 'K1 h]) ==> h.
Proof. intros; unfold get_h; evaluate. Qed.

(** The body of the curried fixpoint, as a tree built from [b] by forks. *)
Definition cbody (b : Combination) : Combination := 'S2['K1 get_h, 'S2['K1 b, 'S2['K1 ('S1 'I), 'K]]].

Lemma cbody_star : forall b,
  cbody b = to_tree (star "r" (Val get_h @@ (Val b @@ ''S2[''I, ''K1 (Ref "r")]))).
Proof. reflexivity. Qed.

Lemma cbody_apply : forall b r u v, b @ ('S2['I, 'K1 r]) ==> u -> get_h @ u ==> v -> cbody b @ r ==> v.
Proof. intros; unfold cbody; ev2. Qed.

Definition cbodyT (x : Term) : Term :=
  ''S2[''K1 (Val get_h), ''S2[''K1 x, Val ('S2['K1 ('S1 'I), 'K])]].

Definition curry : Combination := Eval cbn -[read_Z get_h self_apply wait1] in to_tree
  (star "t" (''wait[Val self_apply, ''S2[''K1 (cbodyT (op read_Z @@ Ref "t")), Val bz]])).

Theorem curry_Z : forall b, curry @ Z b ==> Z (cbody b).
Proof.
  intros b; pose proof (read_Z_eval (Z b)) as Hr; rewrite read_Z_Z in Hr.
  Local Opaque read_Z get_h. unfold curry, Z, cbody. ev2.
Qed.

Theorem curry_concrete : concreteb curry = true. Proof. vm_compute; reflexivity. Qed.

(** Unfolding the curried fixpoint once. *)
Lemma cZ_unfold : forall b x v, cbody b @ Z (cbody b) @r x ==> v -> Z (cbody b) @ x ==> v.
Proof. intros; apply Z_unfold; assumption. Qed.
