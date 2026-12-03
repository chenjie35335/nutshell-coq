From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualTLBRegisterProjection ActualTLBResetProjection LoRFRegisterFacts.
Module CC := LoCircuit.LoCircuit.
Module CR := LoFormalCircuit.LoFormalCircuit.
Module CF := LoFormalExpr.LoFormalExpr.
Module CE := LoRFRegisterFacts.LoRFRegisterFacts.
Strategy -100 [tlb_actual_reg_ids].
Lemma tlb_cycle_root_lookup :
 CC.find_module (0%num) [::lo_module_0] = Some (@FInmod VarOrder.T (0%num) lo_module_0_ports lo_module_0_stmts).
Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts CC.pending CC.reg_ids CC.type_env.

(* This is a contract of the complete successful generated module evaluation,
   not an evaluation of a selected statement projection. *)
Theorem tlb_successful_evaluation_next_register_drivers choices phase previous sample states :
 CR.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 exists state final_types,
 CC.state_at [::] states = Some state /\
 Store.acc (4227%num) (CC.next_registers state) =
 CC.fit (Fuint 1) (CC.value tlb_enable_driver_body (CC.current_values state) final_types) /\
 Store.acc (4281%num) (CC.next_registers state) =
 CC.fit (Fuint 1) (CC.value tlb_valid_driver_body (CC.current_values state) final_types).
Proof.
 move=> Run.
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
 have [enable_word [_ [EnableValue EnableRaw]]] := tlb_full_enable_register_driver_projection
 choices phase [::] known (CC.current_values state) final_types initial_regs raw_regs Drives.
 have [valid_word [_ [ValidValue ValidRaw]]] := tlb_full_valid_register_driver_projection
 choices phase [::] known (CC.current_values state) final_types initial_regs raw_regs Drives.
 rewrite (CF.invalid_free_value tlb_enable_driver_body choices phase [::] (CF.ConnectionBody (4227%num))
 (CC.current_values state) final_types Logic.eq_refl) in EnableValue.
 rewrite (CF.invalid_free_value tlb_valid_driver_body choices phase [::] (CF.ConnectionBody (4281%num))
 (CC.current_values state) final_types Logic.eq_refl) in ValidValue.
 have EnableLegacy := Some_inj EnableValue.
 have ValidLegacy := Some_inj ValidValue.
 rewrite <- EnableLegacy in EnableRaw. rewrite <- ValidLegacy in ValidRaw.
 have EnableNext := tlb_full_enable_reset_projection choices phase [::] known
 (CC.current_values state) final_types raw_regs (CC.next_registers state) Fits.
 have ValidNext := tlb_full_valid_reset_projection choices phase [::] known
 (CC.current_values state) final_types raw_regs (CC.next_registers state) Fits.
 exists state,final_types. split; [exact Root|]. split.
 - by rewrite EnableNext EnableRaw.
 - by rewrite ValidNext ValidRaw.
Qed.
Print Assumptions tlb_successful_evaluation_next_register_drivers.
