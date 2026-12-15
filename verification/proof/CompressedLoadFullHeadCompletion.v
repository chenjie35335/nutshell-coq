From Coq Require Import List ZArith PeanoNat.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require CompressedLoadSynchronizedPacket LoadRetainedOwnerPreviousIncomplete LoadLDResponseFunction LoadSynchronizedReceiptCompletion.
Module CompressedLoadFullHeadCompletion.

















Definition store {choices}(point:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

Definition double_word op:=match op with CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLD|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLDSP=>true|_=>false end.
Definition head_completion op choices inputs initial(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)captured value after_store owner:Prop:=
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
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)<>Some owner \/
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response owner=Some issue /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)=Some owner /\
   is_zero(Store.acc 8256%num(store before))=true /\Store.acc 45304%num(store response)=[::false] /\
   Store.acc 8256%num(store response)=[::true] /\
   EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(store response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response))=
    (if is_zero(Store.acc 1297%num(store response))then Some owner else None))).

Theorem actual_head_completion op choices inputs initial current captured value tail next_inputs next_states
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs next_states)events owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs false=Some next_states ->
 double_word op=true ->is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 head_completion op choices inputs initial current captured value(ActualRegisterLane.ActualRegisterLane.lane_store after)owner.
Proof.
 move=>Initialize Along Execution Ledger Evaluate FullWord Selected Token WB.
 have Load:CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false by destruct op;try discriminate FullWord;reflexivity.
 have Code:CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.function op=3 by destruct op;try discriminate FullWord;reflexivity.
 have[issue[Recorded[Function3[PacketRD[PacketWEN RefRD]]]]]:=CompressedLoadSynchronizedPacket.CompressedLoadSynchronizedPacket.selected_head_issue op choices inputs initial current captured value tail next_inputs next_states after events owner Initialize Along Execution Ledger Evaluate Load Selected Token WB.
 rewrite Code in Function3.
 have Births:=LoadSynchronizedReceiptCompletion.LoadSynchronizedReceiptCompletion.actual_completed_births choices inputs initial current((Some captured,value)::tail)Initialize Along Execution.
 have Birth:=List.Forall_inv Births.
 destruct Birth as[before[response[steps[Born[Path[Normal[Enqueue[Label[Payload Completion]]]]]]]]].
 destruct Completion as[actual_capture[actual_owner[actual_issue[Entry[Captured[RecordedBirth Cases]]]]]].
 change(Some captured=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)in Label.
 change(value=LoadDataQueueContents.LoadDataQueueContents.payload(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)))in Payload.
 rewrite Entry in Label. injection Label as Same. subst actual_capture.
 rewrite Token in Captured. injection Captured as Same. subst actual_owner.
 exists issue,before,response,steps.
 split;first exact Recorded. split;first exact PacketRD. split;first exact PacketWEN. split;first exact RefRD.
 split;first exact Born. split;first exact Path. split;first exact Normal. split;first exact Enqueue.
 split;first exact Entry. split;first exact Token. split;first exact Payload.
 destruct(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response))as[actual|]eqn:Slot.
 - destruct(Nat.eq_dec actual owner)as[Same|Different].
   + subst actual. right.
     have Incomplete:=LoadRetainedOwnerPreviousIncomplete.LoadRetainedOwnerPreviousIncomplete.link_same_owner_previous_incomplete
      MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response captured owner Born Entry Token Slot.
     have ResponseExecution:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_right_execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
      (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born.
     have Origin:=LoadAcceptedWBAncestorMerge.LoadAcceptedWBAncestorMerge.execution_origin MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
      (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response ResponseExecution.
     have Age:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_ex_bound choices
      (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response)owner Origin Slot.
     have NatAge:Nat.lt owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)by apply/ltP;exact Age.
     have Map:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.ancestor_preserves_older_issue MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
      (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current owner Path NatAge.
     have ResponseRecorded:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response owner=Some issue.
     { rewrite -Map. exact Recorded. }
     have[ActualFunction Full]:=LoadLDResponseFunction.LoadLDResponseFunction.same_owner_response_function
      MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices response)
      (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response)
      (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices response)
      owner issue Initialize Along ResponseExecution Slot ResponseRecorded Function3.
     destruct Cases as[Departed|[Previous|[Partial|[Consume NextWB]]]].
     * exfalso. apply Departed. assumption || reflexivity.
     * change(is_zero(Store.acc 8256%num(store before))=false)in Previous.
       change(is_zero(Store.acc 8256%num(store before))=true)in Incomplete.
       rewrite Incomplete in Previous. discriminate Previous.
     * exfalso. rewrite Full in Partial. discriminate Partial.
     * split;first exact ResponseRecorded. split;first reflexivity. split;first exact Incomplete.
       exact(conj Full(conj Consume NextWB)).
   + left. move=>Equal. inversion Equal. contradiction.
 - left. discriminate.
Qed.

End CompressedLoadFullHeadCompletion.
