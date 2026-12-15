From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCMemoryStoreDataSameExecutionStep IMCMemoryBankExecution IMCMemoryObservationBoundary IMCNoExceptionExecutionDomain.
From NutProof Require MemoryAddressFirstInactive MemoryStoreDataAssertionBridge MemoryStoreDataEnableWidthGate MemoryWidthEnableReferenceValid ReferenceMemoryActiveInstruction CheckerValidInitialization OriginalMemoryAddressInitial MemoryWidthInitialInactiveSnapshot MemoryWidthInitialInactiveValues OriginalX0Assertion LoRootInstances.
Module IMCMemoryStoreDataExecutionEndpoint.
Definition bank_execution:=IMCMemoryBankExecution.IMCMemoryBankExecution.bank_execution.
Theorem first_assert79{choices phase initial edge_inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial edge_inputs states)initial_inputs:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 lo_assert_backend_wbu_checker_assert_18_79 choices phase states.
Proof.
 move=>Init.
 apply(MemoryStoreDataAssertionBridge.MemoryStoreDataAssertionBridge.write_from_data_equality view). move=>Enabled.
 have Width:=MemoryStoreDataEnableWidthGate.MemoryStoreDataEnableWidthGate.data_enable_width_enable view Enabled.
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.write_enable_valid view Width.
 have[Checker _]:=ReferenceMemoryActiveInstruction.ReferenceMemoryActiveInstruction.active_instruction_unblocked view(or_introl Valid).
 have Zero:=CheckerValidInitialization.CheckerValidInitialization.first_edge_reference_valid_zero choices initial_inputs initial phase edge_inputs states view Init.
 rewrite Zero in Checker. discriminate Checker.
Qed.
Definition condition79 choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))[::](LoFormalExpr.LoFormalExpr.PropertyEnable 79)lo_module_0_ports lo_module_0_stmts lo_assert_79_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)) ->IMCMemoryConcreteEventSupport.IMCMemoryConcreteEventSupport.store_payload_event(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Theorem actual_assert79 choices inputs initial current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->bank_execution choices inputs initial ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->condition79 choices current ->
 lo_assert_backend_wbu_checker_assert_18_79 choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current).
Proof.
 move=>Init Along Domain Banks Run Condition.
 destruct Run as[reset_inputs edge_inputs states view Init0 Eval Prefix0 Trace0|before after records Past Link Eval].
 - exact(first_assert79 view reset_inputs Init0).
 - exact(IMCMemoryStoreDataSameExecutionStep.IMCMemoryStoreDataSameExecutionStep.store_data79 choices inputs initial before after records Init Along Domain(Banks before records Past)Past Link Eval Condition).
Qed.
Theorem initial_assert79 choices inputs states:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 lo_assert_backend_wbu_checker_assert_18_79 choices LoFormalExpr.LoFormalExpr.Initial states.
Proof.
 move=> Initialize.
 have[view _]:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.successful_initial_view choices inputs states Initialize.
 have Root:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view.
 have Zero:=MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.store_valid_zero view Initialize.
 have WriteOff:=MemoryStoreDataEnableWidthGate.MemoryStoreDataEnableWidthGate.data_false_not_enabled choices LoFormalExpr.LoFormalExpr.Initial(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view)Zero.
 unfold lo_assert_backend_wbu_checker_assert_18_79.
 apply(proj2(LoRootInstances.instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts 79 choices LoFormalExpr.LoFormalExpr.Initial lo_assert_79_enable lo_assert_79_predicate states OriginalX0Assertion.x0_top_lookup OriginalX0Assertion.x0_instance_free)).
 rewrite Root. move=> Enabled. exfalso. exact(WriteOff Enabled).
Qed.
End IMCMemoryStoreDataExecutionEndpoint.
