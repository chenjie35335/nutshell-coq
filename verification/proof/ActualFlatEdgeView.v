From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr
 LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoInputKeys LoEvalInputs LoRFRegisterFacts
 X0ConnectionEquations OriginalALUAssertion.
Module ActualFlatEdgeView.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.



Strategy -100 [nut_pending nut_initial_known].
Record edge_view choices phase previous inputs states : Type := {
 view_state : C.module_state;
 view_initial_store : Store.t;
 view_initial_regs : Store.t;
 view_types : TE.env;
 view_known : seq VarOrder.T;
 view_children : C.circuit_state;
 view_raw_regs : Store.t;
 view_root : C.state_at [::] states = Some view_state;
 view_initialize : R.initialize_regs choices phase [::] lo_module_0_stmts (C.state_at [::] previous)
 (LoFirrtl.upd_typenv_fports (filter C.is_input lo_module_0_ports) (TE.empty _))
 (C.input_store inputs) Store.empty = Some (view_initial_store,view_initial_regs);
 view_settle : R.settle choices phase [::] [::lo_module_0]
 (match C.state_at [::] previous with Some p => C.next_memories p | None => C.initial_memories lo_module_0_stmts end)
 (match C.state_at [::] previous with Some p => C.next_reads p | None => Store.empty end)
 (fun child child_path child_inputs => R.eval_module choices phase 0 [::lo_module_0] child child_path previous child_inputs false)
 (size (C.pending lo_module_0_stmts)) (C.pending lo_module_0_stmts)
 (map fst inputs ++ C.reg_ids lo_module_0_stmts) view_initial_store (C.type_env lo_module_0_ports lo_module_0_stmts) [::] =
 Some (C.current_values view_state,view_types,view_known,view_children);
 view_drives : R.register_drives choices phase [::] lo_module_0_stmts (C.reg_ids lo_module_0_stmts)
 view_known (C.current_values view_state) view_types view_initial_regs = Some view_raw_regs;
 view_fits : R.reset_and_fit choices phase [::] lo_module_0_stmts view_known (C.current_values view_state)
 view_types view_raw_regs = Some (C.next_registers view_state);
 view_nodes : forall sink body, List.In (@Snode VarOrder.T sink body) (C.pending lo_module_0_stmts) ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] view_types (C.current_values view_state) sink body;
 view_connections : forall sink body, List.In (@Sfcnct VarOrder.T sink body) (C.pending lo_module_0_stmts) ->
 NutProof.X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase [::] view_types (C.current_values view_state) sink body
}.
Local Opaque lo_module_0_stmts C.pending C.reg_ids.
Theorem successful_edge_view choices phase previous inputs states :
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false = Some states ->
 exists view : edge_view choices phase previous inputs states, True.
Proof.
 move=> Run.
 have [state [Root Snapshot]] := NutProof.LoRFRegisterFacts.LoRFRegisterFacts.eval_module_edge_snapshot choices phase 1 [::lo_module_0]
 (0%num) [::] previous inputs states Run.
 destruct Snapshot as [ports [statements [initial_store [initial_regs [types [known [children
 [raw_regs [Lookup [Initialize [Settle [Drives Fits]]]]]]]]]]]].
 rewrite nutcore_top_lookup in Lookup. have Equal := Some_inj Lookup.
 have PortsEqual := f_equal (fun m:C.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) Equal.
 have StmtsEqual := f_equal (fun m:C.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) Equal.
 cbn in PortsEqual,StmtsEqual. subst ports statements.
 have Valid : C.valid_sample lo_module_0_ports inputs = true.
 { eapply successful_eval_valid_sample; [exact nutcore_top_lookup|exact Run]. }
 have Disjoint := targets_disjoint_valid_sample _ _ _ _ nutcore_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known.
 have Nodes sink body : List.In (@Snode VarOrder.T sink body) (C.pending lo_module_0_stmts) ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] types (C.current_values state) sink body.
 { move=> Member. eapply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_node_equations; eassumption || exact nut_pending_targets_nodup. }
 have Connections sink body : List.In (@Sfcnct VarOrder.T sink body) (C.pending lo_module_0_stmts) ->
 NutProof.X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase [::] types (C.current_values state) sink body.
 { move=> Member. eapply NutProof.X0ConnectionEquations.X0ConnectionEquations.successful_settle_connection_equations; eassumption || exact nut_pending_targets_nodup. }
 eexists {| view_state := state; view_initial_store := initial_store; view_initial_regs := initial_regs;
 view_types := types; view_known := known; view_children := children; view_raw_regs := raw_regs;
 view_root := Root; view_initialize := Initialize; view_settle := Settle; view_drives := Drives;
 view_fits := Fits; view_nodes := Nodes; view_connections := Connections |}.
 exact I.
Qed.
Arguments view_state {choices phase previous inputs states} _.
Arguments view_initial_store {choices phase previous inputs states} _.
Arguments view_initial_regs {choices phase previous inputs states} _.
Arguments view_types {choices phase previous inputs states} _.
Arguments view_known {choices phase previous inputs states} _.
Arguments view_children {choices phase previous inputs states} _.
Arguments view_raw_regs {choices phase previous inputs states} _.
Arguments view_root {choices phase previous inputs states} _.
Arguments view_initialize {choices phase previous inputs states} _.
Arguments view_settle {choices phase previous inputs states} _.
Arguments view_drives {choices phase previous inputs states} _.
Arguments view_fits {choices phase previous inputs states} _.
Arguments view_nodes {choices phase previous inputs states} _ _ _ _.
Arguments view_connections {choices phase previous inputs states} _ _ _ _.
Print Assumptions successful_edge_view.
End ActualFlatEdgeView.
