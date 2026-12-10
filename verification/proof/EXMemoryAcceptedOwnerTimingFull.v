From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryAcceptedOwnerTiming EXMemoryReportCheckerTiming.
Module EXMemoryAcceptedOwnerTimingFull.
Theorem accepted_full_checker_timing q choices inputs initial sample samples future k states tokens stores entry labels cache query output older edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)
 next_phase next_inputs next_states
 (next:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices next_phase states next_inputs next_states):
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some states ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 exists e id issue,entry=Some e /\ EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\ stores id=Some issue /\
 Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=(if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Some id else None) /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1(ActualRegisterLane.ActualRegisterLane.lane_store next)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens))=
 (if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) && is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store next))then Some id else None).
Proof.
 move=> Whole Initialize Along Support Run E Accepted Full.
 have[e[id[issue Details]]]:=EXMemoryAcceptedOwnerTiming.EXMemoryAcceptedOwnerTiming.accepted_current_owner q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output Initialize Along Support E Accepted.
 destruct Details as[Entry[Token[Recorded[Slot[WB[State[Response[Query[Output Prev]]]]]]]]].
 destruct Prev as[n[oldest[sample0[ptokens[pstores[pentry[plabels[pcache[pquery[poutput[before[Cycle[Previous Incomplete]]]]]]]]]]]]].
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have Timing:=EXMemoryReportCheckerTiming.EXMemoryReportCheckerTiming.full_response_checker_timing q choices inputs initial sample samples future k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle n)oldest sample0 older(LoFormalExpr.LoFormalExpr.Cycle k)edge_inputs before view next_phase next_inputs next_states next e id Whole Initialize Along Run History Entry Token Slot Incomplete State Full Response.
 exists e,id,issue. exact(conj Entry(conj Token(conj Recorded Timing))).
Qed.
Print Assumptions accepted_full_checker_timing.
End EXMemoryAcceptedOwnerTimingFull.
