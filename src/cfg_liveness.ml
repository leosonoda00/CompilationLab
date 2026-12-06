open Cfg
module Set = Collections.StringSet

(* Liveness analysis*)

(* [succs_of_node n] returns the successors of a CFG node (helper). *)
let succs_of_node (n: cfg_node) : int list =
  match n with
  |Cassign (_, _, s) -> [s]
  |Cprint (_, s) -> [s]
  |Ccmp (_, s1, s2) -> [s1; s2]
  |Cnop s -> [s]
  |Creturn _ -> []

(* [vars_in_expr e] returns the set of variables that appear in [e].*)
let rec vars_in_expr (e: expr) =
  match e with
  |Ebinop (_, e1, e2) -> Set.union (vars_in_expr e1) (vars_in_expr e2)
  |Eunop (_, e1) -> vars_in_expr e1
  |Eint _ -> Set.empty
  |Evar x -> Set.singleton x

(* [live_after_node cfg n] returns all live variables after the
   node [n] in a CFG [cfg]. [lives] is the current state of the analysis,
   that is to say a table whose keys are node identifiers of the CFG and
   the values are the sets of live variables before each node.*)
let live_after_node cfg n (lives: (int, Set.t) Hashtbl.t) : Set.t =
  match Hashtbl.find_opt cfg n with
  |None -> Set.empty
  |Some node ->
    (* union of the live-before sets of all successors *)
    List.fold_left
      (fun acc s ->
         match Hashtbl.find_opt lives s with
         |None -> acc
         |Some l -> Set.union acc l)
      Set.empty (succs_of_node node)

(* [live_cfg_node node live_after] returns all live variables
   before a node [node], given the set [live_after] of variables
   alive after this node.*)
let live_cfg_node (node: cfg_node) (live_after: Set.t) =
  match node with
  |Cassign (x, e, _) -> Set.union (Set.remove x live_after) (vars_in_expr e)
  |Cprint (e, _) -> Set.union live_after (vars_in_expr e)
  |Ccmp (e, _, _) -> Set.union live_after (vars_in_expr e)
  |Cnop _ -> live_after
  |Creturn e -> vars_in_expr e

(* [live_cfg_nodes cfg lives] performs one iteration of the fixed point calculation.

   This function updates the current analysis state [lives] and returns a
   boolean indicating whether the computation progressed during this iteration
   (i.e. whether the set of live variables before at least one node changed). *)
let live_cfg_nodes cfg (lives : (int, Set.t) Hashtbl.t) =
  let changed = ref false in
  Hashtbl.iter (fun n node ->
      let after = live_after_node cfg n lives in
      let before = live_cfg_node node after in
      let old =
        match Hashtbl.find_opt lives n with
        |None -> Set.empty
        |Some s -> s in
      if not (Set.equal old before) then changed := true;
      Hashtbl.replace lives n before
    ) cfg;
  !changed

(* [live_cfg_fun f] calculates the set of live variables before each node
   of the CFG by iterating [live_cfg_nodes] until a fixed point is reached.
   *)
let live_cfg_fun (f: cfg_fun) : (int, Set.t) Hashtbl.t =
  let lives = Hashtbl.create 17 in
  (* iterate until nothing changes anymore *)
  let rec loop () =
    if live_cfg_nodes f.cfgfunbody lives then loop () in
  loop ();
  lives