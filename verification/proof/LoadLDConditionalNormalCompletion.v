From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadSynchronizedRetainedHeadCompletion LoadConsumedBeforeAcceptedTrap LoadDepartedBirthConsume EXFunctionFUHistory.
Module LoadLDConditionalNormalCompletion.















Definition store {choices}(point:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

(* Only the unresolved same-head, same-point accepted-response/old-WB
   overlap is constrained. Trap/fault/interrupt behavior elsewhere is free. *)
Definition head_overlap_trap_clear choices inputs initial(current:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)captured owner:Prop:=
 forall before,NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before current ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current=Some captured ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.normal(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)<>Some owner ->is_zero(Store.acc 42680%num(store before))=true.

Definition normal_completion choices inputs initial(current:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)captured value after_store owner:Prop:=
 exists issue before response steps,
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue /\
 Store.acc 8332%num issue=extract 11 7(Store.acc 8378%num issue) /\Store.acc 8333%num issue=[::true] /\
 Store.acc 15936%num after_store=extract 11 7(Store.acc 8378%num issue) /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current /\
 NutProof.MemoryQueueHistory.MemoryQueueHistory.normal(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)))=true /\
 NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)))=true /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response=Some captured /\NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\
 value=LoadDataQueueContents.LoadDataQueueContents.payload(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)) /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response owner=Some issue /\NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)=Some owner /\
 is_zero(Store.acc 8256%num(store before))=true /\Store.acc 45304%num(store response)=[::false] /\
 Store.acc 8256%num(store response)=[::true] /\
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(store response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response))=
  (if is_zero(Store.acc 1297%num(store response))then Some owner else None).

Lemma queued_head_fu choices inputs initial current captured value tail owner:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->
 exists issue,NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue /\Store.acc 8337%num issue=from_nat 3 1.
Proof.
 move=>Initialize Along Execution Token.
 have CurrentExecution:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.actual_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have Trace:=NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)CurrentExecution.
 have History:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.data_history choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have Erased:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.erased_labels choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have DataTrace:EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase((Some captured,value)::tail))
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current).
 { rewrite Erased. exact Trace. }
 have Request:=LoadReceiptRequestCause.LoadReceiptRequestCause.actual_member_request choices inputs initial(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)((Some captured,value)::tail)
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)captured value
  Initialize Along History DataTrace(or_introl Logic.eq_refl).
 destruct Request as[other[issue[descriptor[reference[OtherToken[Recorded[Unit Rest]]]]]]].
 rewrite Token in OtherToken. injection OtherToken as Same. subst other.
 exists issue. exact(conj Recorded Unit).
Qed.

Theorem actual_normal_completion choices inputs initial current captured value tail next_inputs next_states
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs next_states)events owner:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs false=Some next_states ->
 is_zero(Store.acc 28347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 head_overlap_trap_clear choices inputs initial current captured owner ->
 normal_completion choices inputs initial current captured value(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)owner.
Proof.
 move=>Initialize Along Execution Ledger Evaluate Selected Token WB Guard.
 have[queued[Queued Unit]]:=queued_head_fu choices inputs initial current captured value tail owner Initialize Along Execution Token.
 have Completion:=NutProof.LoadSynchronizedRetainedHeadCompletion.LoadSynchronizedRetainedHeadCompletion.actual_head_completion choices inputs initial current captured value tail next_inputs next_states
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
  NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response current steps captured owner
  Born Entry Captured Path Departed WB.
 subst response.
 have[BeforeEX[Reset[Flush[Consume Cause]]]]:=LoadDepartedBirthConsume.LoadDepartedBirthConsume.link_owner_consumed
  NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before current owner Born WB.
 have Age:=LoadDepartedBirthTimestamp.LoadDepartedBirthTimestamp.captured_owner_older_incoming
  NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before current captured owner Born Entry Captured.
 have Map:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_preserves_older_issue NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before current owner Born Age.
 have BeforeRecorded:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before owner=Some issue.
 { rewrite -Map. exact Recorded. }
 have BeforeExecution:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_left_execution NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before current Born.
 have Origin:=LoadAcceptedWBAncestorMerge.LoadAcceptedWBAncestorMerge.execution_origin NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before BeforeExecution.
 have ActualFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)Origin(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))owner BeforeEX.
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
