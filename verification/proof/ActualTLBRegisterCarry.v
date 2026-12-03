From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualTLBRegisterProjection ActualTLBResetProjection LoRFRegisterFacts LoRFInitializationFacts NutCoreStatic.
Module CC := LoCircuit.LoCircuit.
Module CR := LoFormalCircuit.LoFormalCircuit.
Module CF := LoFormalExpr.LoFormalExpr.
Module CE := LoRFRegisterFacts.LoRFRegisterFacts.
Strategy -100 [tlb_actual_reg_ids].
Lemma tlb_cycle_root_lookup :
 CC.find_module (0%num) [::lo_module_0] = Some (@FInmod VarOrder.T (0%num) lo_module_0_ports lo_module_0_stmts).
Proof. reflexivity. Qed.
Module CI := LoRFInitializationFacts.LoRFInitializationFacts.
Module CN := LoFormalNodeEquations.LoFormalNodeEquations.
Module CX := LoFormalExecutionFacts.LoFormalExecutionFacts.
Strategy -100 [tlb_actual_reg_ids nut_initial_known nut_pending].
Lemma tlb_enable_initial_member : (4227%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb_valid_initial_member : (4281%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Local Opaque CC.pending CC.reg_ids.
Lemma tlb_enable_initial_known : List.In (4227%num) nut_initial_known.
Proof. exact (CN.mem_to_list_in (4227%num) nut_initial_known tlb_enable_initial_member). Qed.
Lemma tlb_enable_pending_outside : all (CX.outside_targets (4227%num)) nut_pending = true.
Proof.
 apply CN.outside_targets_from_absent. move=> Target.
 exact (nut_pending_targets_disjoint_initial_known (4227%num) Target tlb_enable_initial_known).
Qed.
Lemma tlb_valid_initial_known : List.In (4281%num) nut_initial_known.
Proof. exact (CN.mem_to_list_in (4281%num) nut_initial_known tlb_valid_initial_member). Qed.
Lemma tlb_valid_pending_outside : all (CX.outside_targets (4281%num)) nut_pending = true.
Proof.
 apply CN.outside_targets_from_absent. move=> Target.
 exact (nut_pending_targets_disjoint_initial_known (4281%num) Target tlb_valid_initial_known).
Qed.
Local Opaque lo_module_0_stmts CC.pending CC.reg_ids CC.type_env.
Theorem tlb_actual_current_registers_from_previous_next choices phase previous previous_state sample states :
 CC.state_at [::] previous = Some previous_state ->
 CR.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 exists state, CC.state_at [::] states = Some state /\
 Store.acc (4227%num) (CC.current_values state) = Store.acc (4227%num) (CC.next_registers previous_state) /\
 Store.acc (4281%num) (CC.current_values state) = Store.acc (4281%num) (CC.next_registers previous_state).
Proof.
 move=> Previous Run.
 have [state [Root Snapshot]] := CE.eval_module_edge_snapshot choices phase 1 [::lo_module_0]
 (0%num) [::] previous sample states Run.
 destruct Snapshot as [ports [statements [initial_store [initial_regs [final_types [known
 [children [raw_regs [Lookup [Initialize [Settle [Drives Fits]]]]]]]]]]]].
 rewrite tlb_cycle_root_lookup in Lookup.
 have Equal := Some_inj Lookup.
 have PortsEqual := f_equal (fun m : CC.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) Equal.
 have StatementsEqual := f_equal (fun m : CC.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) Equal.
 change (lo_module_0_ports = ports) in PortsEqual.
 change (lo_module_0_stmts = statements) in StatementsEqual. subst ports statements.
 rewrite Previous in Initialize.
 have EnableInitialize := Initialize. rewrite tlb_enable_decl_split in EnableInitialize.
 have EnableHeld : Store.acc (4227%num) initial_store = Store.acc (4227%num) (CC.next_registers previous_state) /\
 Store.acc (4227%num) initial_regs = Store.acc (4227%num) (CC.next_registers previous_state).
 { eapply (CI.initialize_inactive_self_held choices phase [::] tlb_enable_decl_prefix tlb_enable_decl_suffix
 previous_state _ _ _ initial_store initial_regs (4227%num) 1 (3624%num));
 [exact tlb_enable_no_later_decl|exact EnableInitialize]. }
 have EnableFrame : Store.acc (4227%num) (CC.current_values state) = Store.acc (4227%num) initial_store.
 { eapply CX.settle_store_frame; [exact Settle|exact tlb_enable_pending_outside]. }
 have ValidInitialize := Initialize. rewrite tlb_valid_decl_split in ValidInitialize.
 have ValidHeld : Store.acc (4281%num) initial_store = Store.acc (4281%num) (CC.next_registers previous_state) /\
 Store.acc (4281%num) initial_regs = Store.acc (4281%num) (CC.next_registers previous_state).
 { eapply (CI.initialize_inactive_self_held choices phase [::] tlb_valid_decl_prefix tlb_valid_decl_suffix
 previous_state _ _ _ initial_store initial_regs (4281%num) 1 (3624%num));
 [exact tlb_valid_no_later_decl|exact ValidInitialize]. }
 have ValidFrame : Store.acc (4281%num) (CC.current_values state) = Store.acc (4281%num) initial_store.
 { eapply CX.settle_store_frame; [exact Settle|exact tlb_valid_pending_outside]. }
 exists state. split; [exact Root|]. split.
 - rewrite EnableFrame. exact (proj1 EnableHeld).
 - rewrite ValidFrame. exact (proj1 ValidHeld).
Qed.
Print Assumptions tlb_actual_current_registers_from_previous_next.
