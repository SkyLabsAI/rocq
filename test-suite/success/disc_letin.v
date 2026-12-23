(* A let-in in a goal is not ζ-neutral, so dnets must not index it as a term
   that matches wildcards only. Likewise for an applied fixpoint when hint
   patterns are approximated through transparent constants. *)

Class Foo (P : Prop) := foo : True.
Definition myand (A B : Prop) := A /\ B.
#[export] Instance foo_and A B : Foo (myand A B) := I.

Goal Foo (myand True True).
Proof. exact _. Qed.

Goal Foo (let x := True in myand x x).
Proof. exact _. Qed.

Goal Foo (let x := True in let y := x in myand x y).
Proof. exact _. Qed.

Goal Foo ((fix f (n : nat) : Prop := match n with 0 => myand True True | S n => f n end) 0).
Proof. exact _. Qed.
