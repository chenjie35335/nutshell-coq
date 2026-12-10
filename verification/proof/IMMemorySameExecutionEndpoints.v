From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadSynchronizedQueueProjection IMBankMemoryObservationStep RFPhaseCorrespondence RFPhaseIndexedReadBridge RFOperandIndexedReadBridge IMNoExceptionStoreDataIndexedAssertionStep IMNoExceptionStoreAddressIndexedAssertionStep IMNoExceptionLoadAddressIndexedAssertionStep.
From NutProof Require MemoryAddressFirstInactive MemoryStoreDataAssertionBridge MemoryStoreDataEnableWidthGate MemoryWidthEnableReferenceValid ReferenceMemoryActiveInstruction CheckerValidInitialization OriginalMemoryAddressInitial MemoryWidthInitialInactiveSnapshot MemoryWidthInitialInactiveValues OriginalX0Assertion LoRootInstances IMBankMemorySameExecutionStep.
Module IMMemorySameExecutionEndpoints.

Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Module I:=RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.
Module U:=RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module Replay:=LoadSynchronizedQueueProjection.LoadSynchronizedQueueProjection.
Module Bank:=IMBankMemoryObservationStep.IMBankMemoryObservationStep.
Module Same:=IMBankMemorySameExecutionStep.IMBankMemorySameExecutionStep.
Module Obs:=IMNoExceptionMemoryObservationBoundary.IMNoExceptionMemoryObservationBoundary.
(* This provider is an internal simultaneous-induction result, not an
   environment predicate or part of supported_run. *)
Definition bank_execution choices inputs initial:Prop:=
 forall current records,S.execution choices initial(Prefix.samples inputs)current records ->Bank.guarded_bank current.
Theorem first_assert79{choices phase initial edge_inputs states}
 (view:V.edge_view choices phase initial edge_inputs states)initial_inputs:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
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
Definition condition79 choices(current:P.point choices):Prop:=
 LoFormalVerification.LoFormalVerification.expr_true choices(F.Cycle(P.cycle choices current))[::](F.PropertyEnable 79)lo_module_0_ports lo_module_0_stmts lo_assert_79_enable(V.view_state(P.actual choices current)) ->Obs.payload_compatible(A.lane_store(P.actual choices current)).
Theorem actual_assert79 choices inputs initial current records:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(Prefix.samples inputs) ->bank_execution choices inputs initial ->
 S.execution choices initial(Prefix.samples inputs)current records ->condition79 choices current ->
 lo_assert_backend_wbu_checker_assert_18_79 choices(F.Cycle(P.cycle choices current))(P.states choices current).
Proof.
 move=>Init Along Domain Banks Run Condition.
 destruct Run as[reset_inputs edge_inputs states view Init0 Eval Prefix0 Trace0|before after records Past Link Eval].
 - exact(first_assert79 view reset_inputs Init0).
 - exact(Same.store_data79 choices inputs initial before after records Init Along Domain(Banks before records Past)Past Link Eval Condition).
Qed.
Definition condition80 choices(current:P.point choices):Prop:=
 LoFormalVerification.LoFormalVerification.expr_true choices(F.Cycle(P.cycle choices current))[::](F.PropertyEnable 80)lo_module_0_ports lo_module_0_stmts lo_assert_80_enable(V.view_state(P.actual choices current)) ->MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical(MemoryStoreAddressFourEventSupport.MemoryStoreAddressFourEventSupport.virtual_address(A.lane_store(P.actual choices current))).
Theorem actual_assert80 choices inputs initial current records:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(Prefix.samples inputs) ->bank_execution choices inputs initial ->
 S.execution choices initial(Prefix.samples inputs)current records ->condition80 choices current ->
 lo_assert_backend_wbu_checker_assert_17_80 choices(F.Cycle(P.cycle choices current))(P.states choices current).
Proof.
 move=>Init Along Domain Banks Run Condition.
 destruct Run as[reset_inputs edge_inputs states view Init0 Eval Prefix0 Trace0|before after records Past Link Eval].
 - exact(MemoryAddressFirstInactive.MemoryAddressFirstInactive.first_assert80 view reset_inputs Init0).
 - exact(Same.store_address80 choices inputs initial before after records Init Along Domain(Banks before records Past)Past Link Eval Condition).
Qed.
Definition condition82 choices(current:P.point choices):Prop:=
 LoFormalVerification.LoFormalVerification.expr_true choices(F.Cycle(P.cycle choices current))[::](F.PropertyEnable 82)lo_module_0_ports lo_module_0_stmts lo_assert_82_enable(V.view_state(P.actual choices current)) ->MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical(MemoryOrdinaryLoadAddressEventSupport.MemoryOrdinaryLoadAddressEventSupport.virtual_address(A.lane_store(P.actual choices current))).
Theorem actual_assert82 choices inputs initial current records:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(Prefix.samples inputs) ->bank_execution choices inputs initial ->
 S.execution choices initial(Prefix.samples inputs)current records ->condition82 choices current ->
 lo_assert_backend_wbu_checker_assert_15_82 choices(F.Cycle(P.cycle choices current))(P.states choices current).
Proof.
 move=>Init Along Domain Banks Run Condition.
 destruct Run as[reset_inputs edge_inputs states view Init0 Eval Prefix0 Trace0|before after records Past Link Eval].
 - exact(MemoryAddressFirstInactive.MemoryAddressFirstInactive.first_assert82 view reset_inputs Init0).
 - exact(Bank.load_address82 choices inputs initial before after Init Along Domain(Banks before records Past)Link Eval Condition).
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
Theorem initial_assertions choices initial_inputs initial:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 lo_assert_backend_wbu_checker_assert_18_79 choices F.Initial initial /\
 lo_assert_backend_wbu_checker_assert_17_80 choices F.Initial initial /\
 lo_assert_backend_wbu_checker_assert_15_82 choices F.Initial initial.
Proof.
 move=>Init. exact(conj(initial_assert79 choices initial_inputs initial Init)
 (conj(OriginalMemoryAddressInitial.OriginalMemoryAddressInitial.initial_assert80 choices initial_inputs initial Init)
 (OriginalMemoryAddressInitial.OriginalMemoryAddressInitial.initial_assert82 choices initial_inputs initial Init))).
Qed.
Print Assumptions actual_assert79.
Print Assumptions actual_assert80.
Print Assumptions actual_assert82.
End IMMemorySameExecutionEndpoints.
