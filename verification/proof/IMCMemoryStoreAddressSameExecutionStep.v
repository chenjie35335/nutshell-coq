From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadSynchronizedQueueProjection IMCMemoryStoreAddressAssertionStep.
Module IMCMemoryStoreAddressSameExecutionStep.
Theorem store_address80 choices inputs initial before after records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))[::](LoFormalExpr.LoFormalExpr.PropertyEnable 80)lo_module_0_ports lo_module_0_stmts lo_assert_80_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)) ->IMCMemoryConcreteEventSupport.IMCMemoryConcreteEventSupport.store_address_event(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))) ->
 lo_assert_backend_wbu_checker_assert_17_80 choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after).
Proof.
 move=>Init Along Domain Previous Past Link Eval Boundary.
 have[labels StoreLink]:=LoadSynchronizedQueueProjection.LoadSynchronizedQueueProjection.incoming_projection MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Eval.
 exact(IMCMemoryStoreAddressAssertionStep.IMCMemoryStoreAddressAssertionStep.actual_joint_step choices inputs initial
  (LoadSynchronizedQueueProjection.LoadSynchronizedQueueProjection.relabel choices before labels)
  (LoadSynchronizedQueueProjection.LoadSynchronizedQueueProjection.relabel choices after(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels
   (MemoryQueueHistory.MemoryQueueHistory.event_of MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices after)labels))
  Init Along Domain Previous StoreLink Eval Boundary).
Qed.
End IMCMemoryStoreAddressSameExecutionStep.
