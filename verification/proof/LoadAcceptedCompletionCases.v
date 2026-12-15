From Coq Require Import List ZArith PeanoNat.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadAcceptedRawResponse EXMemoryAcceptedFlowPhase EXMemoryBackendReportReceipt EXMemoryPendingCompletedStep DUTLSUFullResponseComplete DUTLSUPartialFlagBinary.
Module LoadAcceptedCompletionCases.










(* Actual accepted load responses produce their retained owner internally.
   Departure, previous completion and partial response are preserved cases,
   rather than excluded by an environment cut. *)
Theorem accepted_completion_cases choices inputs initial k older i0 previous i1 states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 previous)
 (response:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous i1 states)
 tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  k.+1 previous i1 states response tokens stores entry labels cache query output ->
 is_zero(Store.acc 9358%num(ActualRegisterLane.ActualRegisterLane.lane_store response))=false ->
 exists e id issue,
 entry=Some e /\EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\stores id=Some issue /\
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens<>Some id \/
  is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=false \/
  Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store response)=[::true] \/
  (Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store response)=[::true] /\
   EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1(ActualRegisterLane.ActualRegisterLane.lane_store response)tokens)=
    (if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store response))then Some id else None))).
Proof.
 move=>Initialize Along Execution Accepted.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) k.+1 previous i1 states response
  tokens stores entry labels cache query output Execution.
 have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial
  k.+1 previous i1 states response tokens stores entry labels cache query output Initialize Along Execution.
 have[Backend[CPU[Inner Rest]]]:=
  EXMemoryAcceptedFlowPhase.EXMemoryAcceptedFlowPhase.accepted_flow_phase
   MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
   k.+1 states tokens stores entry labels cache query output
   (LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 previous i1 before response History Flow Accepted.
 have[credit[e[id[issue[Cache[Entry[Captured[Recorded RestOwner]]]]]]]]:=
  EXMemoryBackendReportReceipt.EXMemoryBackendReportReceipt.backend_report_same_retained_instruction
   MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial k.+1 previous i1 states response
   tokens stores entry labels cache query output Initialize Along Execution Backend.
 exists e,id,issue. split;first exact Entry. split;first exact Captured. split;first exact Recorded.
 destruct(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)as[owner|]eqn:Slot.
 - destruct(Nat.eq_dec owner id)as[Same|Different].
   + subst owner. right.
     case Incomplete:(is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store before))).
     * right. have[b Partial]:=DUTLSUPartialFlagBinary.DUTLSUPartialFlagBinary.partial_bit response.
       destruct b.
       -- left. exact Partial.
       -- right.
          have Prefix:EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.prefix_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)states.
          { destruct Execution;assumption. }
          destruct Prefix as[sample[samples[future[Whole Run]]]].
          have InnerResponse:is_zero(Store.acc 44946%num(ActualRegisterLane.ActualRegisterLane.lane_store response))=false.
          { rewrite(DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid response). exact Backend. }
          have Complete:=DUTLSUFullResponseComplete.DUTLSUFullResponseComplete.full_response_completes response Inner Partial InnerResponse.
          exact(EXMemoryPendingCompletedStep.EXMemoryPendingCompletedStep.completed_owner_step
           MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial sample samples future k.+1 states tokens stores entry labels cache query output
           (LoFormalExpr.LoFormalExpr.Cycle k)older i0 previous(LoFormalExpr.LoFormalExpr.Cycle k.+1)i1 before response e id
           Whole Initialize Along Run History Entry Captured Slot Incomplete Complete).
     * left. reflexivity.
   + left. move=>Equal. inversion Equal. contradiction.
 - left. discriminate.
Qed.
Print Assumptions accepted_completion_cases.
End LoadAcceptedCompletionCases.
