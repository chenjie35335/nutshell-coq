From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadAcceptedRawResponse EXMemoryBackendReportReceipt DUTLSURequestProperties DUTPageFaultSources.
Module LoadAcceptedPageFaultClear.







Theorem accepted_page_fault_clear choices inputs initial k older i0 previous i1 states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 previous)
 (response:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous i1 states)
 tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  k.+1 previous i1 states response tokens stores entry labels cache query output ->
 is_zero(Store.acc 9358%num(ActualRegisterLane.ActualRegisterLane.lane_store response))=false ->
 Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store response)=[::false] /\Store.acc 44973%num(ActualRegisterLane.ActualRegisterLane.lane_store response)=[::false].
Proof.
 move=>Initialize Along Execution Accepted.
 have[_[_[_ Backend]]]:=LoadAcceptedRawResponse.LoadAcceptedRawResponse.accepted_payload
  choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 previous i1 states before response Accepted.
 have[credit[e[id[issue[Cache[Entry[Token[Recorded[Origin[Valid PF]]]]]]]]]]:=
  EXMemoryBackendReportReceipt.EXMemoryBackendReportReceipt.backend_report_same_retained_instruction
   MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial k.+1 previous i1 states response tokens stores entry labels cache query output
   Initialize Along Execution Backend.
 split;first exact PF.
 have Zero:=DUTLSURequestProperties.DUTLSURequestProperties.page_fault_zero response PF.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection response 44973%num 45249%num 1
  ltac:(apply DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.control_equation_pending;cbn[DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.control_equation_statements List.In];tauto)
  (DUTPageFaultSources.DUTPageFaultSources.field_type response 44973%num(erefl true)).
 by rewrite Alias Zero.
Qed.
Print Assumptions accepted_page_fault_clear.
End LoadAcceptedPageFaultClear.
