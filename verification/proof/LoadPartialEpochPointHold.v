From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadAcceptedPartialEpochHold LoadAcceptedPartialEpochClockControls LoadSynchronizedHeadWBMerge EXMemoryPendingOwnerEpochTrap.
Module LoadPartialEpochPointHold.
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
Module M:=MemoryQueueHistory.MemoryQueueHistory.
Module CH:=EXMemoryPendingOwnerEpochTrap.EXMemoryPendingOwnerEpochTrap.
Module Merge:=LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.
Definition store {choices}(p:P.point choices):=A.lane_store(P.actual choices p).
Theorem actual_partial_point_hold choices inputs initial response slot:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot ->
 M.enqueue(M.event_of Q.LoadQueue(V.view_state(P.actual choices response)))=true ->
 M.normal(M.event_of Q.LoadQueue(V.view_state(P.actual choices response)))=true ->
 Store.acc 45304%num(store response)=[::true] ->
 ~CH.current_epoch_trap Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response ->
 exists captured owner issue,P.entry choices response=Some captured /\J.capture_token captured=Some owner /\P.stores choices response owner=Some issue /\
 T.ex_token(P.tokens choices response)=Some owner /\T.wb_token(P.tokens choices response)=None /\
 Store.acc 8256%num(store response)=[::false] /\
 T.ex_token(P.tokens choices slot)=Some owner /\T.wb_token(P.tokens choices slot)=None /\
 P.entry choices slot=Some captured /\Store.acc 45243%num(store slot)=from_nat 2 3 /\Store.acc 45304%num(store slot)=[::true].
Proof.
 move=>Initialize Along Link Accepted Normal Partial EpochClear.
 have NextE:=PF.link_right_execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot Link.
 destruct Link as[k older i0 s0 i1 s1 tok origin captured labels cache query output v0 v1 E Prefix History].
 cbn[P.point_of P.cycle P.states P.previous P.tokens P.stores P.entry P.actual store]in NextE,Accepted,Normal,Partial,EpochClear|-*.
 have Cases:=LoadAcceptedPartialEpochHold.LoadAcceptedPartialEpochHold.accepted_partial_epoch_hold Q.LoadQueue choices inputs initial k s0 tok origin captured labels cache query output older i0 v0 i1 s1 v1 Initialize Along E NextE Accepted Normal Partial.
 destruct Cases as[e[owner[issue[Entry[Token[Recorded[Hold|Trap]]]]]]].
 - exists e,owner,issue. exact(conj Entry(conj Token(conj Recorded Hold))).
 - exfalso. exact(EpochClear Trap).
Qed.
End LoadPartialEpochPointHold.
Print Assumptions LoadPartialEpochPointHold.actual_partial_point_hold.
