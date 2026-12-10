From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalSnapshots LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic OriginalALUAssertion LoRFRegisterFacts LoInputKeys LoEvalInputs X0ConnectionEquations.
Module MemoryWidthInitialInactiveSnapshot.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids.
Record initial_view(choices:LoFormalExpr.LoFormalExpr.invalid_choices)(inputs:seq(VarOrder.T*bits))(states:LoCircuit.LoCircuit.circuit_state):Type:={
 state:LoCircuit.LoCircuit.module_state;types:TE.env;known:seq VarOrder.T;seed:Store.t;children:LoCircuit.LoCircuit.circuit_state;
 root:LoCircuit.LoCircuit.state_at[::]states=Some state;
 settle:LoFormalCircuit.LoFormalCircuit.settle choices LoFormalExpr.LoFormalExpr.Initial[::][::lo_module_0]
 (LoCircuit.LoCircuit.initial_memories lo_module_0_stmts)Store.empty
 (fun child child_path child_inputs=>LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 0[::lo_module_0]child child_path[::]child_inputs true)
 (size(LoCircuit.LoCircuit.pending lo_module_0_stmts))(LoCircuit.LoCircuit.pending lo_module_0_stmts)
 (map fst inputs++LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)seed(LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)[::]=Some(LoCircuit.LoCircuit.current_values state,types,known,children);
 nodes:forall sink body,List.In(@Snode VarOrder.T sink body)(LoCircuit.LoCircuit.pending lo_module_0_stmts)->LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices LoFormalExpr.LoFormalExpr.Initial[::]types(LoCircuit.LoCircuit.current_values state)sink body;
 connections:forall sink body,List.In(@Sfcnct VarOrder.T sink body)(LoCircuit.LoCircuit.pending lo_module_0_stmts)->X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices LoFormalExpr.LoFormalExpr.Initial[::]types(LoCircuit.LoCircuit.current_values state)sink body }.
Theorem successful_initial_view choices inputs states:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->exists view:initial_view choices inputs states,True.
Proof.
 move=> Run.
 have[actual[Root Snapshot]]:=LoFormalSnapshots.LoFormalSnapshots.eval_module_settlement_snapshot choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true states Run.
 destruct Snapshot as[ports[statements[initial_store[initial_regs[final_types[final_known[children[Lookup[Initialize Settle]]]]]]]]].
 rewrite nutcore_top_lookup in Lookup. injection Lookup as Ports Statements. subst ports statements.
 have Valid:LoCircuit.LoCircuit.valid_sample lo_module_0_ports inputs=true.
 { eapply successful_eval_valid_sample;[exact nutcore_top_lookup|exact Run]. }
 have Disjoint:=targets_disjoint_valid_sample _ _ _ _ nutcore_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known.
 have Nodes sink body:List.In(@Snode VarOrder.T sink body)(LoCircuit.LoCircuit.pending lo_module_0_stmts)->LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices LoFormalExpr.LoFormalExpr.Initial[::]final_types(LoCircuit.LoCircuit.current_values actual)sink body.
 { move=> Member. eapply LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_node_equations;eassumption||exact nut_pending_targets_nodup. }
 have Connections sink body:List.In(@Sfcnct VarOrder.T sink body)(LoCircuit.LoCircuit.pending lo_module_0_stmts)->X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices LoFormalExpr.LoFormalExpr.Initial[::]final_types(LoCircuit.LoCircuit.current_values actual)sink body.
 { move=> Member. eapply X0ConnectionEquations.X0ConnectionEquations.successful_settle_connection_equations;eassumption||exact nut_pending_targets_nodup. }
 eexists {|state:=actual;types:=final_types;known:=final_known;seed:=initial_store;children:=children;root:=Root;settle:=Settle;nodes:=Nodes;connections:=Connections|}. exact I.
Qed.
Arguments state {choices inputs states} _.
Arguments types {choices inputs states} _.
Arguments root {choices inputs states} _.
Arguments settle {choices inputs states} _.
Arguments nodes {choices inputs states} _ _ _ _.
Arguments connections {choices inputs states} _ _ _ _.
Print Assumptions successful_initial_view.
End MemoryWidthInitialInactiveSnapshot.
