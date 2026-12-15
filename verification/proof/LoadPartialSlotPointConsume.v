From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadPartialEpochPointHold EXMemoryPendingCompletedControlStep LoadSynchronizedHeadWBMerge.
Module LoadPartialSlotPointConsume.












Definition store {choices}(p:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p).
Theorem actual_partial_point_consumes choices inputs initial response slot writeback captured owner:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)slot writeback ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices slot=Some captured ->NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices slot)=Some owner ->
 Store.acc 8256%num(store response)=[::false] ->
 Store.acc 45243%num(store slot)=from_nat 2 3 ->Store.acc 45304%num(store slot)=[::true] ->
 is_zero(Store.acc 1297%num(store slot))=true ->
 Store.acc 8256%num(store slot)=[::true] /\NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices writeback)=Some owner.
Proof.
 move=>Initialize Along Link WBLink Entry Token Slot Incomplete Mode Partial Reset.
 have Actual:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_right_execution NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot Link.
 have History:=NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices slot)
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices slot)Actual.
 have WBEmpty:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices slot)=None.
 { rewrite(NutProof.LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.link_tokens NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot Link).
   unfold NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens. cbn[NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. rewrite Incomplete /= andbF. reflexivity. }
 have Complete:=DUTLSExecPartialCompletion.DUTLSExecPartialCompletion.partial_slot_completes(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices slot)Mode Partial.
 have Prefix:NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.prefix_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices slot).
 { destruct Actual;assumption. }
 destruct Prefix as[sample[samples[future[Whole Run]]]].
 have[Consume NextWB]:=EXMemoryPendingCompletedControlStep.EXMemoryPendingCompletedControlStep.owned_completed_response
  NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial sample samples future(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices slot)
  (firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices slot))(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices slot)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices slot)captured owner Whole Initialize Along Run History Entry Token Slot WBEmpty Complete.
 split;first exact Consume.
 rewrite(NutProof.LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.link_tokens NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)slot writeback WBLink).
 rewrite Reset in NextWB. exact NextWB.
Qed.
End LoadPartialSlotPointConsume.
Print Assumptions LoadPartialSlotPointConsume.actual_partial_point_consumes.
