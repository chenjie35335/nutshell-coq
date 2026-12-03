From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoRFRegisterFacts TLBRegisterProjection RFBindings.
Module RFContracts.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module E := LoRFRegisterFacts.LoRFRegisterFacts.
Import RFBindings.RFBindings.
Lemma rf_top_lookup : C.find_module (0%num) [::lo_module_0] =
 Some (@FInmod VarOrder.T (0%num) lo_module_0_ports lo_module_0_stmts).
Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending.
Theorem rf1_actual_edge_driver choices phase previous inputs states :
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false = Some states ->
 exists state types word,
 C.state_at [::] states = Some state /\
 F.formal_value choices phase [::] (F.ConnectionBody rf1_id) rf1_driver_body
 (C.current_values state) types = Some word /\
 Store.acc rf1_id (C.next_registers state) = C.fit (Fuint 64) word.
Proof.
 move=> Run.
 have [state [Root Snapshot]] := E.eval_module_edge_snapshot choices phase 1 [::lo_module_0]
 (0%num) [::] previous inputs states Run.
 destruct Snapshot as [ports [statements [initial_store [initial_regs [types [known [children
 [raw_regs [Lookup [Initialize [Settle [Drives Fit]]]]]]]]]]]].
 rewrite rf_top_lookup in Lookup.
 have Equal := Some_inj Lookup.
 have PortsEqual := f_equal (fun m:C.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) Equal.
 have StmtsEqual := f_equal (fun m:C.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) Equal.
 cbn in PortsEqual,StmtsEqual. subst ports statements.
 rewrite {1}rf1_driver_split in Drives.
 have [word [Ready [Value Raw]]] := register_drives_connection_projection choices phase [::]
 rf1_driver_prefix rf1_driver_suffix (C.reg_ids lo_module_0_stmts) known
 (C.current_values state) types initial_regs raw_regs rf1_id rf1_driver_body
 rf1_register_member rf1_driver_no_later_write Drives.
 rewrite rf1_declaration_split in Fit.
 have Final := E.reset_and_fit_inactive_self choices phase [::]
 rf1_declaration_prefix rf1_declaration_suffix known (C.current_values state) types raw_regs
 (C.next_registers state) rf1_id 64 (8145%num)
 rf1_declaration_before_frame rf1_declaration_after_frame Fit.
 exists state,types,word. split; [exact Root|]. split; [exact Value|]. by rewrite Final Raw.
Qed.
Print Assumptions rf1_actual_edge_driver.
End RFContracts.
