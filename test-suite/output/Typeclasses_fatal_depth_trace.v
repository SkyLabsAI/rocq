(* The trace has one line per level of the search, intros included. *)
Class P (n : nat) := {}.
Instance P_forall n : (forall m : nat, P (S n)) -> P n := fun _ => Build_P _.
Set Typeclasses Fatal Depth 6.
Fail Definition z : P 0 := _.
