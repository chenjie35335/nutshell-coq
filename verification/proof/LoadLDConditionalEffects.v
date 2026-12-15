From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadLDConditionalNormalCompletion LoadSynchronizedRetainedHeadEffects.
Module LoadLDConditionalEffects.
















Definition store {choices}(point:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

Lemma normal_completion_effects choices inputs initial current captured value after_store owner:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->NutProof.LoadLDConditionalNormalCompletion.LoadLDConditionalNormalCompletion.normal_completion choices inputs initial current captured value after_store owner ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 Store.acc 8025%num(store current)=value /\Store.acc 8029%num(store current)=[::true] /\Store.acc 8027%num(store current)=Store.acc 15936%num after_store.
Proof.
 move=>Initialize Along Completion WB.
 destruct Completion as[issue[before[response[steps[Recorded[PacketRD[PacketWEN[RefRD[Born[Path[Normal[Enqueue[Entry[Token[Payload Facts]]]]]]]]]]]]]]].
 destruct Facts as[ResponseRecorded[Slot[Incomplete[Full[Consume NextWB]]]]].
 have Reset:is_zero(Store.acc 1297%num(store response))=true.
 { rewrite -(MemoryQueueResetReference.MemoryQueueResetReference.normal_reference_reset(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue). exact Normal. }
 rewrite Reset in NextWB.
 have[Enabled[Destination Flush]]:=NutProof.LoadSynchronizedLDWriteSelection.LoadSynchronizedLDWriteSelection.accepted_point_ex_controls choices inputs initial before response captured owner issue
  Initialize Along Born Enqueue Entry Token Slot ResponseRecorded PacketWEN Incomplete.
 have FU:=NutProof.LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.link_normal_fu choices inputs initial before response captured owner Initialize Along Born Entry Token Slot Incomplete.
 have ResponseExecution:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_right_execution NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born.
 have Result:=LoadAcceptedNonAtomicControls.LoadAcceptedNonAtomicControls.execution_accepted_result
  NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices response)
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response)
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices response)
  value Initialize Along ResponseExecution.
 have[Fresh|[next[rest[Steps[Link Tail]]]]]:=NutProof.LoadSynchronizedReceiptCompletion.LoadSynchronizedReceiptCompletion.birth_outgoing NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current Path.
 - destruct Fresh as[Zero Same]. subst current. exfalso.
   exact(NutProof.LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.ex_wb_distinct NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response owner ResponseExecution Slot WB).
 - have NextSlot:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices next)=Some owner.
   { rewrite(NutProof.LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.link_tokens NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next Link). exact NextWB. }
   have NextExecution:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_right_execution NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next Link.
   have NextOrigin:=LoadAcceptedWBAncestorMerge.LoadAcceptedWBAncestorMerge.execution_origin NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)next NextExecution.
   have[Zero Same]:=LoadWBResponseTimestamp.LoadWBResponseTimestamp.same_wb_point NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
    (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)rest next current owner Tail NextOrigin NextSlot WB.
   have Data:=NutProof.LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.link_fu1_data NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next Link Consume FU.
   have Route:=NutProof.LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.link_accepted_data choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born Enqueue.
   rewrite Route -Payload Result Full in Data.
   have[WEN RD]:=NutProof.LoadSynchronizedLDWriteSelection.LoadSynchronizedLDWriteSelection.actual_link_write_controls NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next issue Link Consume Reset Enabled Destination Flush.
   have Stores:store next=store current:=f_equal(@store choices)Same.
   change(Store.acc 8025%num(store next)=value)in Data.
   change(Store.acc 8029%num(store next)=[::true])in WEN.
   change(Store.acc 8027%num(store next)=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 8332%num issue))in RD.
   rewrite Stores in Data,WEN,RD.
   rewrite PacketRD(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (size_extract 11 7 _)) -RefRD in RD.
   exact(conj Data(conj WEN RD)).
Qed.

Theorem actual_effects choices inputs initial current captured value tail next_inputs next_states
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs next_states)events owner:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs false=Some next_states ->
 is_zero(Store.acc 28347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 NutProof.LoadLDConditionalNormalCompletion.LoadLDConditionalNormalCompletion.head_overlap_trap_clear choices inputs initial current captured owner ->
 Store.acc 8025%num(store current)=value /\Store.acc 8029%num(store current)=[::true] /\Store.acc 8027%num(store current)=Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after).
Proof.
 move=>Initialize Along Execution Ledger Evaluate Selected Token WB Guard.
 have Completion:=NutProof.LoadLDConditionalNormalCompletion.LoadLDConditionalNormalCompletion.actual_normal_completion choices inputs initial current captured value tail next_inputs next_states
  after events owner Initialize Along Execution Ledger Evaluate Selected Token WB Guard.
 exact(normal_completion_effects choices inputs initial current captured value(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)owner Initialize Along Completion WB).
Qed.
Print Assumptions actual_effects.
End LoadLDConditionalEffects.
