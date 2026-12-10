From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadSynchronizedRetainedHeadCompletion LoadAcceptedNonAtomicControls LoadSynchronizedLDWriteSelection.
Module LoadSynchronizedRetainedHeadEffects.
Module HC:=LoadSynchronizedRetainedHeadCompletion.LoadSynchronizedRetainedHeadCompletion.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module SC:=LoadSynchronizedReceiptCompletion.LoadSynchronizedReceiptCompletion.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module Merge:=LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.
Module Sel:=LoadSynchronizedLDWriteSelection.LoadSynchronizedLDWriteSelection.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module L:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition store {choices}(point:P.point choices):=A.lane_store(P.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Definition head_effects choices inputs initial(current:P.point choices)captured value after_store owner:Prop:=
 exists before response steps,
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response /\
 P.ancestor Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current /\
 P.entry choices response=Some captured /\J.capture_token captured=Some owner /\
 value=LoadDataQueueContents.LoadDataQueueContents.payload(V.view_state(P.actual choices response)) /\
 (T.ex_token(P.tokens choices response)<>Some owner \/
  (Store.acc 8025%num(store current)=value /\Store.acc 8029%num(store current)=[::true] /\
   Store.acc 8027%num(store current)=Store.acc 15936%num after_store)).

Lemma completion_effects choices inputs initial current captured value after_store owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 HC.head_completion choices inputs initial current captured value after_store owner ->
 T.wb_token(P.tokens choices current)=Some owner ->
 head_effects choices inputs initial current captured value after_store owner.
Proof.
 move=>Initialize Along[issue[before[response[steps[Recorded[PacketRD[PacketWEN[RefRD[Born[Path[Normal[Enqueue[Entry[Token[Payload Cases]]]]]]]]]]]]]]] WB.
 exists before,response,steps. split;first exact Born. split;first exact Path. split;first exact Entry.
 split;first exact Token. split;first exact Payload.
 destruct Cases as[Departed|[ResponseRecorded[Slot[Incomplete[Full[Consume NextWB]]]]]].
 - left. exact Departed.
 - right.
   have Reset:is_zero(Store.acc 1297%num(store response))=true.
   { rewrite -(MemoryQueueResetReference.MemoryQueueResetReference.normal_reference_reset(P.actual choices response)Q.LoadQueue). exact Normal. }
   rewrite Reset in NextWB.
   have[Enabled[Destination Flush]]:=Sel.accepted_point_ex_controls choices inputs initial before response captured owner issue
    Initialize Along Born Enqueue Entry Token Slot ResponseRecorded PacketWEN Incomplete.
   have FU:=Merge.link_normal_fu choices inputs initial before response captured owner Initialize Along Born Entry Token Slot Incomplete.
   have ResponseExecution:=PF.link_right_execution Q.LoadQueue choices initial
    (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born.
   have Result:=LoadAcceptedNonAtomicControls.LoadAcceptedNonAtomicControls.execution_accepted_result
    Q.LoadQueue choices inputs initial(P.cycle choices response)(P.previous choices response)(P.inputs choices response)
    (P.states choices response)(P.actual choices response)(P.tokens choices response)(P.stores choices response)
    (P.entry choices response)(P.labels choices response)(P.cache choices response)(P.query choices response)(P.output choices response)
    value Initialize Along ResponseExecution.
   have[Fresh|[next[rest[Steps[Link Tail]]]]]:=SC.birth_outgoing Q.LoadQueue choices initial
    (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current Path.
   + destruct Fresh as[Zero Same]. subst current. exfalso.
     exact(Merge.ex_wb_distinct Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response owner ResponseExecution Slot WB).
   + have NextSlot:T.wb_token(P.tokens choices next)=Some owner.
     { rewrite(Merge.link_tokens Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next Link). exact NextWB. }
     have NextExecution:=PF.link_right_execution Q.LoadQueue choices initial
      (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next Link.
     have NextOrigin:=LoadAcceptedWBAncestorMerge.LoadAcceptedWBAncestorMerge.execution_origin Q.LoadQueue choices initial
      (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)next NextExecution.
     have[Zero Same]:=LoadWBResponseTimestamp.LoadWBResponseTimestamp.same_wb_point Q.LoadQueue choices initial
      (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)rest next current owner Tail NextOrigin NextSlot WB.
     have Data:=Merge.link_fu1_data Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next Link Consume FU.
     have Route:=Merge.link_accepted_data choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born Enqueue.
     rewrite Route -Payload Result Full in Data.
     have[WEN RD]:=Sel.actual_link_write_controls Q.LoadQueue choices initial
      (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next issue Link Consume Reset Enabled Destination Flush.
     have Stores:store next=store current:=f_equal(@store choices)Same.
     change(Store.acc 8025%num(store next)=value)in Data.
     change(Store.acc 8029%num(store next)=[::true])in WEN.
     change(Store.acc 8027%num(store next)=C.fit(Fuint 5)(Store.acc 8332%num issue))in RD.
     rewrite Stores in Data,WEN,RD.
     rewrite PacketRD(L.fit_at_width 5 _ (size_extract 11 7 _)) -RefRD in RD.
     exact(conj Data(conj WEN RD)).
Qed.

Theorem actual_head_effects choices inputs initial current captured value tail next_inputs next_states
 (after:V.edge_view choices(F.Cycle(P.cycle choices current).+1)(P.states choices current)next_inputs next_states)events owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)events ->
 R.eval_module choices(F.Cycle(P.cycle choices current).+1)1[::lo_module_0]0%num[::](P.states choices current)next_inputs false=Some next_states ->
 is_zero(Store.acc 28347%num(A.lane_store after))=false ->J.capture_token captured=Some owner ->T.wb_token(P.tokens choices current)=Some owner ->
 head_effects choices inputs initial current captured value(A.lane_store after)owner.
Proof.
 move=>Initialize Along Execution Ledger Evaluate Selected Token WB.
 have Completion:=HC.actual_head_completion choices inputs initial current captured value tail next_inputs next_states
  after events owner Initialize Along Execution Ledger Evaluate Selected Token WB.
 exact(completion_effects choices inputs initial current captured value(A.lane_store after)owner Initialize Along Completion WB).
Qed.
Print Assumptions actual_head_effects.
End LoadSynchronizedRetainedHeadEffects.
