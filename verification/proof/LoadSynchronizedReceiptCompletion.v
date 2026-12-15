From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadSynchronizedReceiptExecution LoadAcceptedCompletionCases.
Module LoadSynchronizedReceiptCompletion.













Definition store {choices}(p:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p).
Definition completion_at {choices}(before response:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 exists e id issue,
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response=Some e /\NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response id=Some issue /\
 (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)<>Some id \/
  is_zero(Store.acc 8256%num(store before))=false \/
  Store.acc 45304%num(store response)=[::true] \/
  (Store.acc 8256%num(store response)=[::true] /\
   NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(store response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response))=
    (if is_zero(Store.acc 1297%num(store response))then Some id else None))).

Lemma link_completion choices inputs initial before response:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)))=true ->
 completion_at before response.
Proof.
 move=>Initialize Along Link Enqueue.
 have Execution:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_right_execution NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Link.
 destruct Link as[k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Past Prefix History].
 cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in Enqueue.
 have Accepted:is_zero(Store.acc 9358%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))=false.
 { apply EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.lsb_true_nonzero.
   change(lsb(Store.acc 9358%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))=true)in Enqueue. exact Enqueue. }
 exact(LoadAcceptedCompletionCases.LoadAcceptedCompletionCases.accepted_completion_cases
  choices inputs initial k older i0 s0 i1 s1 v0 v1 _ _ _ _ _ _ _ Initialize Along Execution Accepted).
Qed.

Definition completed_birth choices inputs initial(current:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(item:NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.record):Prop:=
 exists before response steps,
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current /\
 NutProof.MemoryQueueHistory.MemoryQueueHistory.normal(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)))=true /\
 NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)))=true /\
 item.1=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response /\
 item.2=LoadDataQueueContents.LoadDataQueueContents.payload(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)) /\
 completion_at before response.

Theorem actual_completed_births choices inputs initial current records:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 List.Forall(completed_birth choices inputs initial current)records.
Proof.
 move=>Initialize Along Execution.
 have Births:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.numbered_births choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records Execution.
 eapply List.Forall_impl;last exact Births.
 intros item[before[response[steps[Link[Path[Normal[Enqueue[Label Value]]]]]]]].
 exists before,response,steps. split;first exact Link. split;first exact Path.
 split;first exact Normal. split;first exact Enqueue. split;first exact Label. split;first exact Value.
 exact(link_completion choices inputs initial before response Initialize Along Link Enqueue).
Qed.

(* A surviving birth is either this very point or has a genuine outgoing
   response-to-WB edge in the same original recursive execution. *)
Lemma birth_outgoing q choices initial whole steps response current:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole steps response current ->
 (steps=0 /\response=current) \/
 exists next rest,steps=rest.+1 /\NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole response next /\
  NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole rest next current.
Proof.
 move=>Path. destruct Path as[p|n p middle last Link Tail].
 - left. exact(conj erefl erefl).
 - right. exists middle,n. exact(conj erefl(conj Link Tail)).
Qed.
Print Assumptions actual_completed_births.
End LoadSynchronizedReceiptCompletion.
