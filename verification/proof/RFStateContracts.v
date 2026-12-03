From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic RFBindings LoRFRegisterFacts LoRFInitializationFacts.
Module RFStateContracts.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module E := LoFormalExecutionFacts.LoFormalExecutionFacts.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module Edge := LoRFRegisterFacts.LoRFRegisterFacts.
Module Init := LoRFInitializationFacts.LoRFInitializationFacts.
Import RFBindings.RFBindings.
Strategy -100 [nut_pending nut_initial_known rf1_id].
Lemma rf_state_top_lookup : C.find_module (0%num) [::lo_module_0] =
 Some (@FInmod VarOrder.T (0%num) lo_module_0_ports lo_module_0_stmts).
Proof. reflexivity. Qed.
Lemma rf1_initial_known : (45963%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids.
Lemma rf1_combinational_frame : all (E.outside_targets rf1_id) (C.pending lo_module_0_stmts).
Proof.
 apply N.outside_targets_from_absent. move=> Target.
 apply (nut_pending_targets_disjoint_initial_known rf1_id Target).
 exact (N.mem_to_list_in _ _ rf1_initial_known).
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids.
Local Opaque N.targets_disjoint_known N.pending_targets List.In.
Theorem rf1_current_from_previous_edge choices phase previous inputs states old_state :
 C.state_at [::] previous = Some old_state ->
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false = Some states ->
 exists state, C.state_at [::] states = Some state /\
 Store.acc rf1_id (C.current_values state) = Store.acc rf1_id (C.next_registers old_state).
Proof.
 move=> Previous Run.
 have [state [Root Snapshot]] := Edge.eval_module_edge_snapshot choices phase 1 [::lo_module_0]
 (0%num) [::] previous inputs states Run.
 destruct Snapshot as [ports [statements [initial_store [initial_regs [types [known [children
 [raw_regs [Lookup [Initialize [Settle [Drives Fit]]]]]]]]]]]].
 rewrite rf_state_top_lookup in Lookup.
 have Equal := Some_inj Lookup.
 have PortsEqual := f_equal (fun m:C.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) Equal.
 have StmtsEqual := f_equal (fun m:C.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) Equal.
 cbn in PortsEqual,StmtsEqual. subst ports statements.
 rewrite Previous rf1_declaration_split in Initialize.
 have [Initialized RegInitialized] := Init.initialize_inactive_self_held choices phase [::]
 rf1_declaration_prefix rf1_declaration_suffix old_state _ _ _ initial_store initial_regs
 rf1_id 64 (8145%num) rf1_declaration_after_frame Initialize.
 have Frame : Store.acc rf1_id (C.current_values state) = Store.acc rf1_id initial_store.
 { eapply E.settle_store_frame; [exact Settle|exact rf1_combinational_frame]. }
 exists state. split; [exact Root|]. by rewrite Frame Initialized.
Qed.
Print Assumptions rf1_combinational_frame.
Print Assumptions rf1_current_from_previous_edge.
End RFStateContracts.
