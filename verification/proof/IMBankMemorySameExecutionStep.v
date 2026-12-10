From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadSynchronizedQueueProjection IMBankMemoryObservationStep RFPhaseCorrespondence RFPhaseIndexedReadBridge RFOperandIndexedReadBridge IMNoExceptionStoreDataIndexedAssertionStep IMNoExceptionStoreAddressIndexedAssertionStep IMNoExceptionLoadAddressIndexedAssertionStep.
Module IMBankMemorySameExecutionStep.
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
Theorem store_data79 choices inputs initial before after records:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(Prefix.samples inputs) ->Bank.guarded_bank before ->
 S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 (LoFormalVerification.LoFormalVerification.expr_true choices(F.Cycle(P.cycle choices after))[::](F.PropertyEnable 79)lo_module_0_ports lo_module_0_stmts lo_assert_79_enable(V.view_state(P.actual choices after)) ->IMNoExceptionMemoryObservationBoundary.IMNoExceptionMemoryObservationBoundary.payload_compatible(A.lane_store(P.actual choices after))) ->
 lo_assert_backend_wbu_checker_assert_18_79 choices(F.Cycle(P.cycle choices after))(P.states choices after).
Proof.
 move=>Init Along Domain Previous Past Link Eval Boundary.
 have[labels StoreLink]:=Replay.incoming_projection Q.StoreQueue choices initial(Prefix.samples inputs)before after records Past Link Eval.
 exact(Bank.store_data79 choices inputs initial
  (Replay.relabel choices before labels)
  (Replay.relabel choices after(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels
   (MemoryQueueHistory.MemoryQueueHistory.event_of Q.StoreQueue(V.view_state(P.actual choices after)))(P.entry choices after)labels))
  Init Along Domain Previous StoreLink Eval Boundary).
Qed.
Theorem store_address80 choices inputs initial before after records:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(Prefix.samples inputs) ->Bank.guarded_bank before ->
 S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 (LoFormalVerification.LoFormalVerification.expr_true choices(F.Cycle(P.cycle choices after))[::](F.PropertyEnable 80)lo_module_0_ports lo_module_0_stmts lo_assert_80_enable(V.view_state(P.actual choices after)) ->MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical(MemoryStoreAddressFourEventSupport.MemoryStoreAddressFourEventSupport.virtual_address(A.lane_store(P.actual choices after)))) ->
 lo_assert_backend_wbu_checker_assert_17_80 choices(F.Cycle(P.cycle choices after))(P.states choices after).
Proof.
 move=>Init Along Domain Previous Past Link Eval Boundary.
 have[labels StoreLink]:=Replay.incoming_projection Q.StoreQueue choices initial(Prefix.samples inputs)before after records Past Link Eval.
 exact(Bank.store_address80 choices inputs initial
  (Replay.relabel choices before labels)
  (Replay.relabel choices after(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels
   (MemoryQueueHistory.MemoryQueueHistory.event_of Q.StoreQueue(V.view_state(P.actual choices after)))(P.entry choices after)labels))
  Init Along Domain Previous StoreLink Eval Boundary).
Qed.
End IMBankMemorySameExecutionStep.
Print Assumptions IMBankMemorySameExecutionStep.store_data79.
Print Assumptions IMBankMemorySameExecutionStep.store_address80.
