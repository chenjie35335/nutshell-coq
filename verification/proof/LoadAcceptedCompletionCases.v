From Coq Require Import List ZArith PeanoNat.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadAcceptedRawResponse EXMemoryAcceptedFlowPhase EXMemoryBackendReportReceipt EXMemoryPendingCompletedStep DUTLSUFullResponseComplete DUTLSUPartialFlagBinary.
Module LoadAcceptedCompletionCases.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module Trace:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.

(* Actual accepted load responses produce their retained owner internally.
   Departure, previous completion and partial response are preserved cases,
   rather than excluded by an environment cut. *)
Theorem accepted_completion_cases choices inputs initial k older i0 previous i1 states
 (before:V.edge_view choices(F.Cycle k)older i0 previous)
 (response:V.edge_view choices(F.Cycle k.+1)previous i1 states)
 tokens stores entry labels cache query output:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EF.execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  k.+1 previous i1 states response tokens stores entry labels cache query output ->
 is_zero(Store.acc 9358%num(A.lane_store response))=false ->
 exists e id issue,
 entry=Some e /\J.capture_token e=Some id /\stores id=Some issue /\
 (T.ex_token tokens<>Some id \/
  is_zero(Store.acc 8256%num(A.lane_store before))=false \/
  Store.acc 45304%num(A.lane_store response)=[::true] \/
  (Store.acc 8256%num(A.lane_store response)=[::true] /\
   T.wb_token(T.advance_tokens k.+1(A.lane_store response)tokens)=
    (if is_zero(Store.acc 1297%num(A.lane_store response))then Some id else None))).
Proof.
 move=>Initialize Along Execution Accepted.
 have History:=EF.projects_trace Q.LoadQueue choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) k.+1 previous i1 states response
  tokens stores entry labels cache query output Execution.
 have[Flow Window]:=EF.execution_preserves_flow Q.LoadQueue choices inputs initial
  k.+1 previous i1 states response tokens stores entry labels cache query output Initialize Along Execution.
 have[Backend[CPU[Inner Rest]]]:=
  EXMemoryAcceptedFlowPhase.EXMemoryAcceptedFlowPhase.accepted_flow_phase
   Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
   k.+1 states tokens stores entry labels cache query output
   (F.Cycle k)(F.Cycle k.+1)older i0 previous i1 before response History Flow Accepted.
 have[credit[e[id[issue[Cache[Entry[Captured[Recorded RestOwner]]]]]]]]:=
  EXMemoryBackendReportReceipt.EXMemoryBackendReportReceipt.backend_report_same_retained_instruction
   Q.LoadQueue choices inputs initial k.+1 previous i1 states response
   tokens stores entry labels cache query output Initialize Along Execution Backend.
 exists e,id,issue. split;first exact Entry. split;first exact Captured. split;first exact Recorded.
 destruct(T.ex_token tokens)as[owner|]eqn:Slot.
 - destruct(Nat.eq_dec owner id)as[Same|Different].
   + subst owner. right.
     case Incomplete:(is_zero(Store.acc 8256%num(A.lane_store before))).
     * right. have[b Partial]:=DUTLSUPartialFlagBinary.DUTLSUPartialFlagBinary.partial_bit response.
       destruct b.
       -- left. exact Partial.
       -- right.
          have Prefix:EF.prefix_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)states.
          { destruct Execution;assumption. }
          destruct Prefix as[sample[samples[future[Whole Run]]]].
          have InnerResponse:is_zero(Store.acc 44946%num(A.lane_store response))=false.
          { rewrite(DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid response). exact Backend. }
          have Complete:=DUTLSUFullResponseComplete.DUTLSUFullResponseComplete.full_response_completes response Inner Partial InnerResponse.
          exact(EXMemoryPendingCompletedStep.EXMemoryPendingCompletedStep.completed_owner_step
           Q.LoadQueue choices inputs initial sample samples future k.+1 states tokens stores entry labels cache query output
           (F.Cycle k)older i0 previous(F.Cycle k.+1)i1 before response e id
           Whole Initialize Along Run History Entry Captured Slot Incomplete Complete).
     * left. reflexivity.
   + left. move=>Equal. inversion Equal. contradiction.
 - left. discriminate.
Qed.
Print Assumptions accepted_completion_cases.
End LoadAcceptedCompletionCases.
