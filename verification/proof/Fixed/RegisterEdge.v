From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs.
From NutFixed Require Import UpdatedStatic.

Module RegisterEdge.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportNodes.
Module E := LoFormalExecutionFacts.LoFormalExecutionFacts.

(* The current values, the initialized registers and the values saved
   for the next sample all come from a single call to eval_module. *)
Definition edge choices phase previous sample (resetting:bool) (state:C.module_state) :=
 exists start initial te,
 R.initialize_regs choices phase [::] lo_module_0_stmts
    (if resetting then None else C.state_at [::] previous)
    (LoFirrtl.upd_typenv_fports (filter C.is_input lo_module_0_ports) (TE.empty _))
    (C.input_store sample) Store.empty = Some (start,initial) /\
 (forall v, all (E.outside_targets v) nut_pending ->
    Store.acc v (C.current_values state) = Store.acc v start) /\
 (forall v e, List.In (@Snode VarOrder.T v e) nut_pending ->
    N.final_node_equation choices phase [::] te (C.current_values state) v e) /\
 (if resetting then C.next_registers state = initial else
    exists known raw,
     R.register_drives choices phase [::] lo_module_0_stmts (C.reg_ids lo_module_0_stmts)
      known (C.current_values state) te initial = Some raw /\
     R.reset_and_fit choices phase [::] lo_module_0_stmts known (C.current_values state)
      te raw = Some (C.next_registers state)).

Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env.
Strategy -100 [nut_pending nut_initial_known].
Theorem evaluated choices phase previous sample resetting states :
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting =
 Some states -> exists state, C.state_at [::] states = Some state /\
   edge choices phase previous sample resetting state.
Proof.
 cbn [R.eval_module]. rewrite nutcore_top_lookup. move=> Run.
 case Guard:(all (fun p=>C.explicit (C.port_type p)) lo_module_0_ports && all C.supported lo_module_0_stmts &&
   uniq (map C.port_id lo_module_0_ports ++ flatten (map C.declared lo_module_0_stmts)) &&
   uniq (flatten (map C.drivers lo_module_0_stmts)) && C.valid_sample lo_module_0_ports sample) in Run;
   last discriminate.
 have /andP[_ Valid] := Guard.
 set prev := (if resetting then None else C.state_at [::] previous) in Run.
 case Init:(R.initialize_regs choices phase [::] lo_module_0_stmts prev
   (LoFirrtl.upd_typenv_fports (filter C.is_input lo_module_0_ports) (TE.empty _))
   (C.input_store sample) Store.empty) => [[start initial]|] in Run; last discriminate.
 case Settle:(R.settle choices phase [::] [::lo_module_0]
   (match prev with Some p => C.next_memories p | None => C.initial_memories lo_module_0_stmts end)
   (match prev with Some p => C.next_reads p | None => Store.empty end)
   (fun child path inputs => R.eval_module choices phase 0 [::lo_module_0] child path previous inputs resetting)
   (size (C.pending lo_module_0_stmts)) (C.pending lo_module_0_stmts)
   (map fst sample ++ C.reg_ids lo_module_0_stmts) start
   (C.type_env lo_module_0_ports lo_module_0_stmts) [::]) => [[[[s te] known] kids]|] in Run; last discriminate.
 case Outputs:(C.all_known (map C.port_id (filter (fun q=>~~ C.is_input q) lo_module_0_ports)) known)
   in Run; last discriminate.
 have Disjoint := targets_disjoint_valid_sample _ _ _ _
    nutcore_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known.
 have Nodes := N.successful_settle_node_equations _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Settle nut_pending_targets_nodup Disjoint.
 have Frame v : all (E.outside_targets v) nut_pending -> Store.acc v s = Store.acc v start.
 { eapply E.settle_store_frame; exact Settle. }
 destruct resetting.
 - move: Run => [<-]. eexists. split; first reflexivity.
   exists start,initial,te. exact (conj Init (conj Frame (conj Nodes Logic.eq_refl))).
 - case Drives:(R.register_drives choices phase [::] lo_module_0_stmts
     (C.reg_ids lo_module_0_stmts) known s te initial) => [raw|] in Run; last discriminate.
   case Mem:(C.edge_memories lo_module_0_stmts known s
    (match prev with Some p => C.next_memories p | None => C.initial_memories lo_module_0_stmts end)
    (match prev with Some p => C.next_reads p | None => Store.empty end)) => [[mm rd]|] in Run; last discriminate.
   case Fits:(R.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw) => [final|]
     in Run; last discriminate.
   move: Run => [<-]. eexists. split; first reflexivity.
   exists start,initial,te. split; first exact Init. split; first exact Frame. split; first exact Nodes.
   exists known,raw. exact (conj Drives Fits).
Qed.
Print Assumptions evaluated.
End RegisterEdge.
