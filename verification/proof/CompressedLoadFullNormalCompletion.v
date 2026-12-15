From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require CompressedLoadFullHeadCompletion LoadConsumedBeforeAcceptedTrap LoadDepartedBirthConsume EXFunctionFUHistory.
Module CompressedLoadFullNormalCompletion.















Definition store {choices}(point:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

(* Only the unresolved same-head, same-point accepted-response/old-WB
   overlap is constrained. Trap/fault/interrupt behavior elsewhere is free. *)
Definition head_overlap_trap_clear choices inputs initial(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)captured owner:Prop:=
 forall before,EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before current ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current=Some captured ->
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)<>Some owner ->is_zero(Store.acc 42680%num(store before))=true.

Definition normal_completion op choices inputs initial(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)captured value after_store owner:Prop:=
 exists issue before response steps,
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue /\
 Store.acc 8332%num issue=CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination op(Store.acc 8378%num issue) /\Store.acc 8333%num issue=[::true] /\
 CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination op(Store.acc 9773%num after_store)=CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination op(Store.acc 8378%num issue) /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current /\
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)))=true /\
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)))=true /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response=Some captured /\EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\
 value=LoadDataQueueContents.LoadDataQueueContents.payload(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)) /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response owner=Some issue /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)=Some owner /\
 is_zero(Store.acc 8256%num(store before))=true /\Store.acc 45304%num(store response)=[::false] /\
 Store.acc 8256%num(store response)=[::true] /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(store response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response))=
  (if is_zero(Store.acc 1297%num(store response))then Some owner else None).

Lemma queued_head_fu choices inputs initial current captured value tail owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->
 exists issue,EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue /\Store.acc 8337%num issue=from_nat 3 1.
Proof.
 move=>Initialize Along Execution Token.
 have CurrentExecution:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.actual_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)CurrentExecution.
 have History:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.data_history choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have Erased:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.erased_labels choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have DataTrace:EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(LoadDataReceiptHistory.LoadDataReceiptHistory.erase((Some captured,value)::tail))
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current).
 { rewrite Erased. exact Trace. }
 have Request:=LoadReceiptRequestCause.LoadReceiptRequestCause.actual_member_request choices inputs initial(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)((Some captured,value)::tail)
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)captured value
  Initialize Along History DataTrace(or_introl Logic.eq_refl).
 destruct Request as[other[issue[descriptor[reference[OtherToken[Recorded[Unit Rest]]]]]]].
 rewrite Token in OtherToken. injection OtherToken as Same. subst other.
 exists issue. exact(conj Recorded Unit).
Qed.

Theorem actual_normal_completion op choices inputs initial current captured value tail next_inputs next_states
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs next_states)events owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs false=Some next_states ->
 CompressedLoadFullHeadCompletion.CompressedLoadFullHeadCompletion.double_word op=true ->is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 head_overlap_trap_clear choices inputs initial current captured owner ->
 normal_completion op choices inputs initial current captured value(ActualRegisterLane.ActualRegisterLane.lane_store after)owner.
Proof.
 move=>Initialize Along Execution Ledger Evaluate FullWord Selected Token WB Guard.
 have[queued[Queued Unit]]:=queued_head_fu choices inputs initial current captured value tail owner Initialize Along Execution Token.
 have Completion:=CompressedLoadFullHeadCompletion.CompressedLoadFullHeadCompletion.actual_head_completion op choices inputs initial current captured value tail next_inputs next_states
  after events owner Initialize Along Execution Ledger Evaluate FullWord Selected Token WB.
 destruct Completion as[issue[before[response[steps[Recorded[PacketRD[PacketWEN[RefRD[Born[Path[Normal[Enqueue[Entry[Captured[Payload Cases]]]]]]]]]]]]]]].
 rewrite Recorded in Queued. injection Queued as Same. subst queued.
 exists issue,before,response,steps.
 split;first exact Recorded. split;first exact PacketRD. split;first exact PacketWEN. split;first exact RefRD.
 split;first exact Born. split;first exact Path. split;first exact Normal. split;first exact Enqueue.
 split;first exact Entry. split;first exact Captured. split;first exact Payload.
 destruct Cases as[Departed|Facts];last exact Facts.
 exfalso.
 have[Zero Same]:=LoadDepartedBirthTimestamp.LoadDepartedBirthTimestamp.departed_birth_is_current
  MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response current steps captured owner
  Born Entry Captured Path Departed WB.
 subst response.
 have[BeforeEX[Reset[Flush[Consume Cause]]]]:=LoadDepartedBirthConsume.LoadDepartedBirthConsume.link_owner_consumed
  MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before current owner Born WB.
 have Age:=LoadDepartedBirthTimestamp.LoadDepartedBirthTimestamp.captured_owner_older_incoming
  MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before current captured owner Born Entry Captured.
 have Map:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_preserves_older_issue MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before current owner Born Age.
 have BeforeRecorded:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before owner=Some issue.
 { rewrite -Map. exact Recorded. }
 have BeforeExecution:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_left_execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before current Born.
 have Origin:=LoadAcceptedWBAncestorMerge.LoadAcceptedWBAncestorMerge.execution_origin MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before BeforeExecution.
 have ActualFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))owner BeforeEX.
 rewrite BeforeRecorded in ActualFU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in ActualFU. rewrite Unit in ActualFU.
 have BeforeFU:Store.acc 7967%num(store before)=from_nat 3 1 by exact ActualFU.
 have Trap:=LoadConsumedBeforeAcceptedTrap.LoadConsumedBeforeAcceptedTrap.actual_link_consume_accepted_requires_trap
  choices inputs initial before current owner Initialize Along Born Enqueue BeforeEX BeforeFU Flush Consume.
 have Clear:=Guard before Born Entry Normal Enqueue Departed.
 change(is_zero(Store.acc 42680%num(store before))=false)in Trap.
 rewrite Clear in Trap. discriminate Trap.
Qed.

End CompressedLoadFullNormalCompletion.
