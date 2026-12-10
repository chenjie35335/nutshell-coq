From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadSynchronizedRetainedHeadCompletion LoadConsumedBeforeAcceptedTrap LoadDepartedBirthConsume EXFunctionFUHistory.
Module LoadLDConditionalNormalCompletion.
Module HC:=LoadSynchronizedRetainedHeadCompletion.LoadSynchronizedRetainedHeadCompletion.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module H:=LoadDataReceiptHistory.LoadDataReceiptHistory.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module MQ:=MemoryQueueHistory.MemoryQueueHistory.
Definition store {choices}(point:P.point choices):=A.lane_store(P.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

(* Only the unresolved same-head, same-point accepted-response/old-WB
   overlap is constrained. Trap/fault/interrupt behavior elsewhere is free. *)
Definition head_overlap_trap_clear choices inputs initial(current:P.point choices)captured owner:Prop:=
 forall before,P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before current ->
 P.entry choices current=Some captured ->
 MQ.normal(MQ.event_of Q.LoadQueue(V.view_state(P.actual choices current)))=true ->
 MQ.enqueue(MQ.event_of Q.LoadQueue(V.view_state(P.actual choices current)))=true ->
 T.ex_token(P.tokens choices current)<>Some owner ->is_zero(Store.acc 42680%num(store before))=true.

Definition normal_completion choices inputs initial(current:P.point choices)captured value after_store owner:Prop:=
 exists issue before response steps,
 P.stores choices current owner=Some issue /\
 Store.acc 8332%num issue=extract 11 7(Store.acc 8378%num issue) /\Store.acc 8333%num issue=[::true] /\
 Store.acc 15936%num after_store=extract 11 7(Store.acc 8378%num issue) /\
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response /\
 P.ancestor Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current /\
 MQ.normal(MQ.event_of Q.LoadQueue(V.view_state(P.actual choices response)))=true /\
 MQ.enqueue(MQ.event_of Q.LoadQueue(V.view_state(P.actual choices response)))=true /\
 P.entry choices response=Some captured /\J.capture_token captured=Some owner /\
 value=LoadDataQueueContents.LoadDataQueueContents.payload(V.view_state(P.actual choices response)) /\
 P.stores choices response owner=Some issue /\T.ex_token(P.tokens choices response)=Some owner /\
 is_zero(Store.acc 8256%num(store before))=true /\Store.acc 45304%num(store response)=[::false] /\
 Store.acc 8256%num(store response)=[::true] /\
 T.wb_token(T.advance_tokens(P.cycle choices response)(store response)(P.tokens choices response))=
  (if is_zero(Store.acc 1297%num(store response))then Some owner else None).

Lemma queued_head_fu choices inputs initial current captured value tail owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 J.capture_token captured=Some owner ->
 exists issue,P.stores choices current owner=Some issue /\Store.acc 8337%num issue=from_nat 3 1.
Proof.
 move=>Initialize Along Execution Token.
 have CurrentExecution:=S.actual_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have Trace:=EF.projects_trace Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  (P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.actual choices current)
  (P.tokens choices current)(P.stores choices current)(P.entry choices current)(P.labels choices current)(P.cache choices current)(P.query choices current)(P.output choices current)CurrentExecution.
 have History:=S.data_history choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have Erased:=S.erased_labels choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have DataTrace:EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history Q.LoadQueue choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(P.cycle choices current)(P.states choices current)
  (P.tokens choices current)(P.stores choices current)(P.entry choices current)(H.erase((Some captured,value)::tail))
  (P.cache choices current)(P.query choices current)(P.output choices current).
 { rewrite Erased. exact Trace. }
 have Request:=LoadReceiptRequestCause.LoadReceiptRequestCause.actual_member_request choices inputs initial(P.cycle choices current)(P.states choices current)
  (P.tokens choices current)(P.stores choices current)(P.entry choices current)((Some captured,value)::tail)
  (P.cache choices current)(P.query choices current)(P.output choices current)captured value
  Initialize Along History DataTrace(or_introl Logic.eq_refl).
 destruct Request as[other[issue[descriptor[reference[OtherToken[Recorded[Unit Rest]]]]]]].
 rewrite Token in OtherToken. injection OtherToken as Same. subst other.
 exists issue. exact(conj Recorded Unit).
Qed.

Theorem actual_normal_completion choices inputs initial current captured value tail next_inputs next_states
 (after:V.edge_view choices(F.Cycle(P.cycle choices current).+1)(P.states choices current)next_inputs next_states)events owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)events ->
 R.eval_module choices(F.Cycle(P.cycle choices current).+1)1[::lo_module_0]0%num[::](P.states choices current)next_inputs false=Some next_states ->
 is_zero(Store.acc 28347%num(A.lane_store after))=false ->J.capture_token captured=Some owner ->T.wb_token(P.tokens choices current)=Some owner ->
 head_overlap_trap_clear choices inputs initial current captured owner ->
 normal_completion choices inputs initial current captured value(A.lane_store after)owner.
Proof.
 move=>Initialize Along Execution Ledger Evaluate Selected Token WB Guard.
 have[queued[Queued Unit]]:=queued_head_fu choices inputs initial current captured value tail owner Initialize Along Execution Token.
 have Completion:=HC.actual_head_completion choices inputs initial current captured value tail next_inputs next_states
  after events owner Initialize Along Execution Ledger Evaluate Selected Token WB.
 destruct Completion as[issue[before[response[steps[Recorded[PacketRD[PacketWEN[RefRD[Born[Path[Normal[Enqueue[Entry[Captured[Payload Cases]]]]]]]]]]]]]]].
 rewrite Recorded in Queued. injection Queued as Same. subst queued.
 exists issue,before,response,steps.
 split;first exact Recorded. split;first exact PacketRD. split;first exact PacketWEN. split;first exact RefRD.
 split;first exact Born. split;first exact Path. split;first exact Normal. split;first exact Enqueue.
 split;first exact Entry. split;first exact Captured. split;first exact Payload.
 destruct Cases as[Departed|Facts];last exact Facts.
 exfalso.
 have[Zero Same]:=LoadDepartedBirthTimestamp.LoadDepartedBirthTimestamp.departed_birth_is_current
  Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response current steps captured owner
  Born Entry Captured Path Departed WB.
 subst response.
 have[BeforeEX[Reset[Flush[Consume Cause]]]]:=LoadDepartedBirthConsume.LoadDepartedBirthConsume.link_owner_consumed
  Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before current owner Born WB.
 have Age:=LoadDepartedBirthTimestamp.LoadDepartedBirthTimestamp.captured_owner_older_incoming
  Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before current captured owner Born Entry Captured.
 have Map:=PF.link_preserves_older_issue Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before current owner Born Age.
 have BeforeRecorded:P.stores choices before owner=Some issue.
 { rewrite -Map. exact Recorded. }
 have BeforeExecution:=PF.link_left_execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before current Born.
 have Origin:=LoadAcceptedWBAncestorMerge.LoadAcceptedWBAncestorMerge.execution_origin Q.LoadQueue choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before BeforeExecution.
 have ActualFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices(P.cycle choices before)(P.states choices before)
  (P.tokens choices before)(P.stores choices before)Origin(V.view_state(P.actual choices before))(V.view_root(P.actual choices before))owner BeforeEX.
 rewrite BeforeRecorded in ActualFU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in ActualFU. rewrite Unit in ActualFU.
 have BeforeFU:Store.acc 7967%num(store before)=from_nat 3 1 by exact ActualFU.
 have Trap:=LoadConsumedBeforeAcceptedTrap.LoadConsumedBeforeAcceptedTrap.actual_link_consume_accepted_requires_trap
  choices inputs initial before current owner Initialize Along Born Enqueue BeforeEX BeforeFU Flush Consume.
 have Clear:=Guard before Born Entry Normal Enqueue Departed.
 change(is_zero(Store.acc 42680%num(store before))=false)in Trap.
 rewrite Clear in Trap. discriminate Trap.
Qed.
Print Assumptions actual_normal_completion.
End LoadLDConditionalNormalCompletion.
