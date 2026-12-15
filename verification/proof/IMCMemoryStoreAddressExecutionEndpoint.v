From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCMemoryStoreAddressSameExecutionStep IMCMemoryBankExecution IMCMemoryObservationBoundary IMCNoExceptionExecutionDomain.
From NutProof Require MemoryAddressFirstInactive MemoryStoreDataAssertionBridge MemoryStoreDataEnableWidthGate MemoryWidthEnableReferenceValid ReferenceMemoryActiveInstruction CheckerValidInitialization OriginalMemoryAddressInitial MemoryWidthInitialInactiveSnapshot MemoryWidthInitialInactiveValues OriginalX0Assertion LoRootInstances.
Module IMCMemoryStoreAddressExecutionEndpoint.
Definition bank_execution:=IMCMemoryBankExecution.IMCMemoryBankExecution.bank_execution.
Theorem first_assert80{choices phase initial edge_inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial edge_inputs states)initial_inputs:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 lo_assert_backend_wbu_checker_assert_17_80 choices phase states.
Proof. move=>Init. exact(MemoryAddressFirstInactive.MemoryAddressFirstInactive.first_assert80 view initial_inputs Init).
Qed.
Definition condition80 choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))[::](LoFormalExpr.LoFormalExpr.PropertyEnable 80)lo_module_0_ports lo_module_0_stmts lo_assert_80_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)) ->IMCMemoryConcreteEventSupport.IMCMemoryConcreteEventSupport.store_address_event(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Theorem actual_assert80 choices inputs initial current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->bank_execution choices inputs initial ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->condition80 choices current ->
 lo_assert_backend_wbu_checker_assert_17_80 choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current).
Proof.
 move=>Init Along Domain Banks Run Condition.
 destruct Run as[reset_inputs edge_inputs states view Init0 Eval Prefix0 Trace0|before after records Past Link Eval].
 - exact(first_assert80 view reset_inputs Init0).
 - exact(IMCMemoryStoreAddressSameExecutionStep.IMCMemoryStoreAddressSameExecutionStep.store_address80 choices inputs initial before after records Init Along Domain(Banks before records Past)Past Link Eval Condition).
Qed.
Theorem initial_assert80 choices inputs states:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 lo_assert_backend_wbu_checker_assert_17_80 choices LoFormalExpr.LoFormalExpr.Initial states.
Proof. move=>Initialize. exact(OriginalMemoryAddressInitial.OriginalMemoryAddressInitial.initial_assert80 choices inputs states Initialize).
Qed.
End IMCMemoryStoreAddressExecutionEndpoint.
