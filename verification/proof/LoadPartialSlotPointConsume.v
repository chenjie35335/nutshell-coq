From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadPartialEpochPointHold EXMemoryPendingCompletedControlStep LoadSynchronizedHeadWBMerge.
Module LoadPartialSlotPointConsume.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module E:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module Merge:=LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.
Definition store {choices}(p:P.point choices):=A.lane_store(P.actual choices p).
Theorem actual_partial_point_consumes choices inputs initial response slot writeback captured owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)slot writeback ->
 P.entry choices slot=Some captured ->J.capture_token captured=Some owner ->T.ex_token(P.tokens choices slot)=Some owner ->
 Store.acc 8256%num(store response)=[::false] ->
 Store.acc 45243%num(store slot)=from_nat 2 3 ->Store.acc 45304%num(store slot)=[::true] ->
 is_zero(Store.acc 1297%num(store slot))=true ->
 Store.acc 8256%num(store slot)=[::true] /\T.wb_token(P.tokens choices writeback)=Some owner.
Proof.
 move=>Initialize Along Link WBLink Entry Token Slot Incomplete Mode Partial Reset.
 have Actual:=PF.link_right_execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot Link.
 have History:=E.projects_trace Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  (P.cycle choices slot)(P.previous choices slot)(P.inputs choices slot)(P.states choices slot)(P.actual choices slot)
  (P.tokens choices slot)(P.stores choices slot)(P.entry choices slot)(P.labels choices slot)(P.cache choices slot)(P.query choices slot)(P.output choices slot)Actual.
 have WBEmpty:T.wb_token(P.tokens choices slot)=None.
 { rewrite(Merge.link_tokens Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot Link).
   unfold T.advance_tokens. cbn[T.wb_token]. rewrite Incomplete /= andbF. reflexivity. }
 have Complete:=DUTLSExecPartialCompletion.DUTLSExecPartialCompletion.partial_slot_completes(P.actual choices slot)Mode Partial.
 have Prefix:E.prefix_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(P.states choices slot).
 { destruct Actual;assumption. }
 destruct Prefix as[sample[samples[future[Whole Run]]]].
 have[Consume NextWB]:=EXMemoryPendingCompletedControlStep.EXMemoryPendingCompletedControlStep.owned_completed_response
  Q.LoadQueue choices inputs initial sample samples future(P.cycle choices slot)(P.states choices slot)(P.tokens choices slot)(P.stores choices slot)(P.entry choices slot)(P.labels choices slot)(P.cache choices slot)(P.query choices slot)(P.output choices slot)
  (F.Cycle(P.cycle choices slot))(P.previous choices slot)(P.inputs choices slot)(P.actual choices slot)captured owner Whole Initialize Along Run History Entry Token Slot WBEmpty Complete.
 split;first exact Consume.
 rewrite(Merge.link_tokens Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)slot writeback WBLink).
 rewrite Reset in NextWB. exact NextWB.
Qed.
End LoadPartialSlotPointConsume.
Print Assumptions LoadPartialSlotPointConsume.actual_partial_point_consumes.
