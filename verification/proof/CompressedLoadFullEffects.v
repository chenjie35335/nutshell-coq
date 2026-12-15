From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require CompressedLoadFullNormalCompletion LoadSynchronizedRetainedHeadEffects.
Module CompressedLoadFullEffects.
















Definition store {choices}(point:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

Lemma normal_completion_effects op choices inputs initial current captured value after_store owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->CompressedLoadFullNormalCompletion.CompressedLoadFullNormalCompletion.normal_completion op choices inputs initial current captured value after_store owner ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 Store.acc 8025%num(store current)=value /\Store.acc 8029%num(store current)=[::true] /\Store.acc 8027%num(store current)=CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination op(Store.acc 9773%num after_store).
Proof.
 move=>Initialize Along Completion WB.
 destruct Completion as[issue[before[response[steps[Recorded[PacketRD[PacketWEN[RefRD[Born[Path[Normal[Enqueue[Entry[Token[Payload Facts]]]]]]]]]]]]]]].
 destruct Facts as[ResponseRecorded[Slot[Incomplete[Full[Consume NextWB]]]]].
 have Reset:is_zero(Store.acc 1297%num(store response))=true.
 { rewrite -(MemoryQueueResetReference.MemoryQueueResetReference.normal_reference_reset(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue). exact Normal. }
 rewrite Reset in NextWB.
 have[Enabled[Destination Flush]]:=LoadSynchronizedLDWriteSelection.LoadSynchronizedLDWriteSelection.accepted_point_ex_controls choices inputs initial before response captured owner issue
  Initialize Along Born Enqueue Entry Token Slot ResponseRecorded PacketWEN Incomplete.
 have FU:=LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.link_normal_fu choices inputs initial before response captured owner Initialize Along Born Entry Token Slot Incomplete.
 have ResponseExecution:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_right_execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born.
 have Result:=LoadAcceptedNonAtomicControls.LoadAcceptedNonAtomicControls.execution_accepted_result
  MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices response)
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response)
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices response)
  value Initialize Along ResponseExecution.
 have[Fresh|[next[rest[Steps[Link Tail]]]]]:=LoadSynchronizedReceiptCompletion.LoadSynchronizedReceiptCompletion.birth_outgoing MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current Path.
 - destruct Fresh as[Zero Same]. subst current. exfalso.
   exact(LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.ex_wb_distinct MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response owner ResponseExecution Slot WB).
 - have NextSlot:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices next)=Some owner.
   { rewrite(LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.link_tokens MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next Link). exact NextWB. }
   have NextExecution:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_right_execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next Link.
   have NextOrigin:=LoadAcceptedWBAncestorMerge.LoadAcceptedWBAncestorMerge.execution_origin MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)next NextExecution.
   have[Zero Same]:=LoadWBResponseTimestamp.LoadWBResponseTimestamp.same_wb_point MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
    (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)rest next current owner Tail NextOrigin NextSlot WB.
   have Data:=LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.link_fu1_data MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next Link Consume FU.
   have Route:=LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.link_accepted_data choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born Enqueue.
   rewrite Route -Payload Result Full in Data.
   have[WEN RD]:=LoadSynchronizedLDWriteSelection.LoadSynchronizedLDWriteSelection.actual_link_write_controls MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next issue Link Consume Reset Enabled Destination Flush.
   have Stores:store next=store current:=f_equal(@store choices)Same.
   change(Store.acc 8025%num(store next)=value)in Data.
   change(Store.acc 8029%num(store next)=[::true])in WEN.
   change(Store.acc 8027%num(store next)=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 8332%num issue))in RD.
   rewrite Stores in Data,WEN,RD.
   rewrite PacketRD(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination_size op _)) -RefRD in RD.
   exact(conj Data(conj WEN RD)).
Qed.

Theorem actual_effects op choices inputs initial current captured value tail next_inputs next_states
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs next_states)events owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs false=Some next_states ->
 CompressedLoadFullHeadCompletion.CompressedLoadFullHeadCompletion.double_word op=true ->is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 CompressedLoadFullNormalCompletion.CompressedLoadFullNormalCompletion.head_overlap_trap_clear choices inputs initial current captured owner ->
 Store.acc 8025%num(store current)=value /\Store.acc 8029%num(store current)=[::true] /\Store.acc 8027%num(store current)=CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination op(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 move=>Initialize Along Execution Ledger Evaluate FullWord Selected Token WB Guard.
 have Completion:=CompressedLoadFullNormalCompletion.CompressedLoadFullNormalCompletion.actual_normal_completion op choices inputs initial current captured value tail next_inputs next_states
  after events owner Initialize Along Execution Ledger Evaluate FullWord Selected Token WB Guard.
 exact(normal_completion_effects op choices inputs initial current captured value(ActualRegisterLane.ActualRegisterLane.lane_store after)owner Initialize Along Completion WB).
Qed.

End CompressedLoadFullEffects.
