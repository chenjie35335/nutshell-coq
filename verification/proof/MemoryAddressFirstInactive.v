From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MemoryStoreAddressAssertionBridge MemoryLoadAddressAssertionBridge MemoryStoreAddressEnableWidthGate MemoryLoadAddressEnableWidthGate CheckerValidInitialization ReferenceMemoryActiveInstruction MemoryWidthEnableReferenceValid.
Module MemoryAddressFirstInactive.
Theorem first_assert80 {choices phase initial edge_inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial edge_inputs states)initial_inputs:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 lo_assert_backend_wbu_checker_assert_17_80 choices phase states.
Proof.
 move=>Initialize.
 apply(MemoryStoreAddressAssertionBridge.MemoryStoreAddressAssertionBridge.write_from_address_equality view). move=>Enabled.
 have Width:=MemoryStoreAddressEnableWidthGate.MemoryStoreAddressEnableWidthGate.address_enable_width_enable view Enabled.
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.write_enable_valid view Width.
 have[Checker _]:=ReferenceMemoryActiveInstruction.ReferenceMemoryActiveInstruction.active_instruction_unblocked view(or_introl Valid).
 have Zero:=CheckerValidInitialization.CheckerValidInitialization.first_edge_reference_valid_zero choices initial_inputs initial phase edge_inputs states view Initialize.
 rewrite Zero in Checker. discriminate Checker.
Qed.
Theorem first_assert82 {choices phase initial edge_inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial edge_inputs states)initial_inputs:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 lo_assert_backend_wbu_checker_assert_15_82 choices phase states.
Proof.
 move=>Initialize.
 apply(MemoryLoadAddressAssertionBridge.MemoryLoadAddressAssertionBridge.read_from_address_equality view). move=>Enabled.
 have Width:=MemoryLoadAddressEnableWidthGate.MemoryLoadAddressEnableWidthGate.address_enable_width_enable view Enabled.
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.read_enable_valid view Width.
 have[Checker _]:=ReferenceMemoryActiveInstruction.ReferenceMemoryActiveInstruction.active_instruction_unblocked view(or_intror Valid).
 have Zero:=CheckerValidInitialization.CheckerValidInitialization.first_edge_reference_valid_zero choices initial_inputs initial phase edge_inputs states view Initialize.
 rewrite Zero in Checker. discriminate Checker.
Qed.
Print Assumptions first_assert80.
Print Assumptions first_assert82.
End MemoryAddressFirstInactive.
