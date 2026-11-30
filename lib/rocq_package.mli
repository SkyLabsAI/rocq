(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** Rocq package (encoded as a findlib package). *)
type t = {
  name : string;
  (** Package name (fully-qualified findlib package name). *)
  dir : string;
  (** Directory holding the package's Rocq files (first argument of "-Q" or
      "-R"). *)
  logpath : string;
  (** Logical path associated to the directory (second argument of "-Q" or
      "-R"). *)
  implicit : bool;
  (** Whether the package uses the implicit load-path semantics of "-R" rather
      than the strict semantics of "-Q". *)
}

(** [resolve ps] uses findlib to resolve the Rocq packages [ps], together with
    their transitive dependencies. A user error is triggered if a package does
    not exist, or if a dependency loop is found. *)
val resolve : string list -> t list

(** [resolve_for_rocq ~boot ps] resolves [ps] as [resolve]. Outside boot mode,
    [rocq-core] is implicitly included in the package set. *)
val resolve_for_rocq : boot:bool -> string list -> t list
