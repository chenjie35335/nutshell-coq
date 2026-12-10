From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadSynchronizedReceiptExecution LoadAcceptedCompletionCases.
Module LoadSynchronizedReceiptCompletion.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module H:=LoadDataReceiptHistory.LoadDataReceiptHistory.
Module E:=MemoryQueueHistory.MemoryQueueHistory.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Definition store {choices}(p:P.point choices):=A.lane_store(P.actual choices p).
Definition completion_at {choices}(before response:P.point choices):Prop:=
 exists e id issue,
 P.entry choices response=Some e /\J.capture_token e=Some id /\P.stores choices response id=Some issue /\
 (T.ex_token(P.tokens choices response)<>Some id \/
  is_zero(Store.acc 8256%num(store before))=false \/
  Store.acc 45304%num(store response)=[::true] \/
  (Store.acc 8256%num(store response)=[::true] /\
   T.wb_token(T.advance_tokens(P.cycle choices response)(store response)(P.tokens choices response))=
    (if is_zero(Store.acc 1297%num(store response))then Some id else None))).

Lemma link_completion choices inputs initial before response:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response ->
 E.enqueue(E.event_of Q.LoadQueue(V.view_state(P.actual choices response)))=true ->
 completion_at before response.
Proof.
 move=>Initialize Along Link Enqueue.
 have Execution:=PF.link_right_execution Q.LoadQueue choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Link.
 destruct Link as[k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Past Prefix History].
 cbn[P.point_of P.actual]in Enqueue.
 have Accepted:is_zero(Store.acc 9358%num(A.lane_store v1))=false.
 { apply EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.lsb_true_nonzero.
   change(lsb(Store.acc 9358%num(A.lane_store v1))=true)in Enqueue. exact Enqueue. }
 exact(LoadAcceptedCompletionCases.LoadAcceptedCompletionCases.accepted_completion_cases
  choices inputs initial k older i0 s0 i1 s1 v0 v1 _ _ _ _ _ _ _ Initialize Along Execution Accepted).
Qed.

Definition completed_birth choices inputs initial(current:P.point choices)(item:H.record):Prop:=
 exists before response steps,
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response /\
 P.ancestor Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current /\
 E.normal(E.event_of Q.LoadQueue(V.view_state(P.actual choices response)))=true /\
 E.enqueue(E.event_of Q.LoadQueue(V.view_state(P.actual choices response)))=true /\
 item.1=P.entry choices response /\
 item.2=LoadDataQueueContents.LoadDataQueueContents.payload(V.view_state(P.actual choices response)) /\
 completion_at before response.

Theorem actual_completed_births choices inputs initial current records:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 List.Forall(completed_birth choices inputs initial current)records.
Proof.
 move=>Initialize Along Execution.
 have Births:=S.numbered_births choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records Execution.
 eapply List.Forall_impl;last exact Births.
 intros item[before[response[steps[Link[Path[Normal[Enqueue[Label Value]]]]]]]].
 exists before,response,steps. split;first exact Link. split;first exact Path.
 split;first exact Normal. split;first exact Enqueue. split;first exact Label. split;first exact Value.
 exact(link_completion choices inputs initial before response Initialize Along Link Enqueue).
Qed.

(* A surviving birth is either this very point or has a genuine outgoing
   response-to-WB edge in the same original recursive execution. *)
Lemma birth_outgoing q choices initial whole steps response current:
 P.ancestor q choices initial whole steps response current ->
 (steps=0 /\response=current) \/
 exists next rest,steps=rest.+1 /\P.link q choices initial whole response next /\
  P.ancestor q choices initial whole rest next current.
Proof.
 move=>Path. destruct Path as[p|n p middle last Link Tail].
 - left. exact(conj erefl erefl).
 - right. exists middle,n. exact(conj erefl(conj Link Tail)).
Qed.
Print Assumptions actual_completed_births.
End LoadSynchronizedReceiptCompletion.
