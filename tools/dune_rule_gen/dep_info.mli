(************************************************************************)
(* This file is licensed under The MIT License                          *)
(* See LICENSE for more information                                     *)
(************************************************************************)

type t

(** [make ~args ~dir_infos] computes dependency information for the Coq
    modules in [dir_infos]. *)
val make : args:Arg.t list -> dir_infos:Coq_module.t Dir_info.t list -> t

(** [lookup di filename] return the direct dependencies of [filename]. *)
val lookup : dep_info:t -> Path.t -> Coqdeplib.Dep_info.Dep.t list

(** [transitive di filename] returns all dependencies needed to load the direct
    dependencies of [filename]. *)
val transitive : dep_info:t -> Path.t -> Coqdeplib.Dep_info.Dep.t list
