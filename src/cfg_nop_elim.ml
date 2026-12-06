open Prog
open Utils
open Cfg
open Report
open Options
module Set = Collections.IntSet

(* Elimination of NOPs.*)

(* Successors of a node (helper). *)
let succs_of_node (n: cfg_node) : int list =
  match n with
  |Cassign (_, _, s) -> [s]
  |Cprint (_, s) -> [s]
  |Ccmp (_, s1, s2) -> [s1; s2]
  |Cnop s -> [s]
  |Creturn _ -> []

(* [nop_transitions cfg] gives the list of NOP transitions in a CFG.

   If node [n] contains [Cnop s], then [(n,s)] should be in the result.
*)
let nop_transitions (cfgfunbody: (int, cfg_node) Hashtbl.t) : (int * int) list =
  let l =
    Hashtbl.fold (fun n node acc ->
        match node with
        |Cnop s -> (n, s) :: acc
        | _ -> acc
      ) cfgfunbody [] in
  (* sorted so that the result does not depend on hash table order *)
  List.sort compare l


(* [follow n l visited] gives the first successor reachable from [n] that is
   not a NOP. To find the successor of a NOP node, we use the list
   [l] as produced previously. As a reminder [(x,y)] in [l] means
   that there is a transition from a node [x] which contains an instruction [Cnop
   y].

   The [visited] set is used to avoid loops.
   *)
let rec follow (n: int) (l: (int * int) list) (visited: Set.t) : int =
  if Set.mem n visited then n  (* cycle of NOPs: stop here *)
  else
    match List.assoc_opt n l with
    |None -> n  (* [n] is not a NOP: end of the chain *)
    |Some s -> follow s l (Set.add n visited)

(* [nop_transitions_closed] contains pairs [(n,s)] such that node [n] starts a
   chain of NOPs ending at node [s]. The course instructors are happy to
   provide this function. *)
let nop_transitions_closed cfgfunbody =
  List.map (fun (node_id, node) ->
      (node_id, follow node_id (nop_transitions cfgfunbody) Set.empty))
    (nop_transitions cfgfunbody)

(* We will now rewrite our program to replace the
   successors [s] of each node of the CFG in the following way: if [s] is the
   beginning of a chain of NOPs, we replace [s] with the end of that chain,
   thereby eliminating the NOP nodes. *)

(* [replace_succ nop_succs s] gives the new name of the node [s], using the
   list [nop_succs] (as returned by [nop_transitions_closed]).*)
let replace_succ nop_succs s =
  match List.assoc_opt s nop_succs with
  |Some t -> t
  |None -> s

(* [replace_succs nop_succs n] replaces node [n] with an equivalent node whose
   successors have been replaced using [nop_succs]. *)
let replace_succs nop_succs (n: cfg_node) =
  match n with
  |Cassign (x, e, s) -> Cassign (x, e, replace_succ nop_succs s)
  |Cprint (e, s) -> Cprint (e, replace_succ nop_succs s)
  |Ccmp (e, s1, s2) -> Ccmp (e, replace_succ nop_succs s1, replace_succ nop_succs s2)
  |Cnop s -> Cnop (replace_succ nop_succs s)
  |Creturn _ -> n

(* [nop_elim_fun f] applies the [replace_succs] function to each node in the CFG.*)
let nop_elim_fun ({ cfgfunargs; cfgfunbody; cfgentry } as f: cfg_fun) =
  let nop_transf = nop_transitions_closed cfgfunbody in
  (* We use the [Collections.hashtbl_filter_map f h] function which allows you to apply a
     function at each node of [h] and eliminate those for which [f] returns
     [None].

     We want to eliminate nodes that have no predecessors
     (inaccessible), and apply the [replace_succs] function to the nodes which
     will remain.
  *)
  let new_entry = replace_succ nop_transf cfgentry in
  (* A node has a predecessor if it is the (new) entry point or the successor
     of some node, once successors have been rewritten. *)
  let referenced =
    Hashtbl.fold (fun _ node acc ->
        List.fold_left (fun a s -> Set.add s a) acc
          (succs_of_node (replace_succs nop_transf node))
      ) cfgfunbody (Set.singleton new_entry) in
  let cfgfunbody = Collections.hashtbl_filter_map (fun n node ->
      if Set.mem n referenced
      then Some (replace_succs nop_transf node)
      else None
    ) cfgfunbody in
  (* The returned function contains the new [cfgfunbody] computed above, and
     its entry point is transformed accordingly. *)
  {f with cfgfunbody; cfgentry = replace_succ nop_transf cfgentry }

let nop_elim_gdef gd =
  match gd with
    Gfun f -> Gfun (nop_elim_fun f)

let nop_elimination cp =
  if !Options.no_cfg_ne
  then cp
  else assoc_map nop_elim_gdef cp

let pass_nop_elimination cfg =
  let cfg = nop_elimination cfg in
  record_compile_result "NopElim";
  OK cfg