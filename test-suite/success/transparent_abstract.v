Class by_transparent_abstract {T} (x : T) := make_by_transparent_abstract : T.
#[export] Hint Extern 0 (@by_transparent_abstract ?T ?x) => change T; transparent_abstract exact_no_check x : typeclass_instances.

Goal True /\ True.
Proof.
  split.
  transparent_abstract exact I using foo.
  let x := (eval hnf in foo) in constr_eq x I.
  let x := constr:(ltac:(constructor) : True) in
  let T := type of x in
  let x := constr:(_ : by_transparent_abstract x) in
  let x := (eval cbv delta [by_transparent_abstract] in (let y : T := x in y)) in
  pose x as x'.
  simpl in x'.
  let v := eval cbv [x'] in x' in tryif constr_eq v I then fail 0 else idtac.
  hnf in x'.
  let v := eval cbv [x'] in x' in tryif constr_eq v I then idtac else fail 0.
  exact x'.
Defined.
Check eq_refl : I = foo.
Eval compute in foo.

Lemma transparent_abstract_in_opaque_type :
  (ltac:(transparent_abstract exact True using type_subterm) : Prop).
Proof.
  let value := eval hnf in type_subterm in
  constr_eq value True.
  exact I.
Qed.

Check eq_refl : type_subterm = True.

Lemma transparent_abstract_in_opaque_type_and_body :
  (ltac:(transparent_abstract exact True using type_and_body_subterm) : Prop).
Proof. transparent_abstract exact I. Qed.

Check eq_refl : type_and_body_subterm = True.

Lemma transparent_abstract_in_opaque_body : True.
Proof. transparent_abstract exact I using body_subterm. Qed.

Fail Check body_subterm.

Lemma transparent_abstract_in_aborted_type :
  (ltac:(transparent_abstract exact True using aborted_subterm) : Prop).
Abort.

Fail Check aborted_subterm.

Lemma transparent_abstract_in_started_aborted_type :
  (ltac:(transparent_abstract exact True using started_aborted_subterm) : Prop).
Proof. idtac.
Abort.

Fail Check started_aborted_subterm.

Lemma transparent_abstract_in_admitted_type :
  (ltac:(transparent_abstract exact True using admitted_subterm) : Prop).
Proof. Admitted.

Check eq_refl : admitted_subterm = True.
