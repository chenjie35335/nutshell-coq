From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryAcceptedOwnerTimingPartial ReferenceMemoryValidBoolean MemoryQueueReferenceDequeue.
Module EXMemoryAcceptedNoEarlyReference.
Lemma checker_none_reference_false {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)tokens q:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=None ->
 MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store view)=false.
Proof.
 move=> [_[_ Checker]] Empty.
 have Inactive:is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in Checker.
   rewrite Empty in Checker. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied]in Checker.
   destruct(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity. discriminate Checker. }
 destruct q;unfold MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid.
 - rewrite(ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_valid_characterization view)Inactive. reflexivity.
 - rewrite(ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.store_valid_characterization view)Inactive. reflexivity.
Qed.
Lemma wb_none_next_reference_false choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)(k:nat)tokens q:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=None ->
 MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store after)=false.
Proof.
 move=> Valid Empty.
 have NextValid:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_preserves_slot_validity choices p0 p1 older i0 s0 i1 s1 before after k tokens Valid.
 apply(checker_none_reference_false after(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)q NextValid).
 unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens.
 cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token]. rewrite Empty.
 destruct(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store before)));reflexivity.
Qed.
Section Accepted.
Context (q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)(choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (inputs:seq(VarOrder.T*seq bits))(initial:LoCircuit.LoCircuit.circuit_state)(k:nat)
 (older:LoCircuit.LoCircuit.circuit_state)(edge_inputs:seq(VarOrder.T*bits))(states:LoCircuit.LoCircuit.circuit_state)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)
 (tokens:EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens)(stores:nat->option Store.t)
 (entry:option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture)(labels:seq(option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture))
 (cache query output:option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture).
Hypothesis Initialize:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Support:MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial.
Hypothesis E:EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output.
Hypothesis Accepted:is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Theorem accepted_next_reference_false q' p1 i1 s1
 (next:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 states i1 s1):
 MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q'(ActualRegisterLane.ActualRegisterLane.lane_store next)=false.
Proof.
 have[e[id[issue[Entry[Token[Recorded[Slot[WB Rest]]]]]]]]:=EXMemoryAcceptedOwnerTiming.EXMemoryAcceptedOwnerTiming.accepted_current_owner q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output Initialize Along Support E Accepted.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have Valid:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.actual_validity q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs view History.
 exact(wb_none_next_reference_false choices(LoFormalExpr.LoFormalExpr.Cycle k)p1 older edge_inputs states i1 s1 view next k tokens q' Valid WB).
Qed.
Theorem accepted_partial_next_wb_none:
 Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=None.
Proof.
 move=> Partial.
 case Reset:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last first.
 - unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens.
   cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. rewrite Reset. reflexivity.
 - have[e[id[issue[Entry[Token[Recorded[Slot[WB[State[Response Other]]]]]]]]]]:=EXMemoryAcceptedOwnerTiming.EXMemoryAcceptedOwnerTiming.accepted_current_owner q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output Initialize Along Support E Accepted.
   have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
   have Prefix:=EXMemoryAcceptedOwnerTimingPartial.EXMemoryAcceptedOwnerTimingPartial.execution_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
   destruct Prefix as[sample[samples[future[Whole Run]]]].
   have RawReset:is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite -(EXMemorySuccessfulReportResetOrigin.EXMemorySuccessfulReportResetOrigin.same_execution_reset_alias _ _ _ _ _ _ _ _ view _ _ _ _ _ _ _ E). exact Reset. }
   have Busy:is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
   { rewrite State. reflexivity. }
   have Window:MemoryProofSupportLayers.MemoryProofSupportLayers.memory_window(ActualRegisterLane.ActualRegisterLane.lane_store view).
   { right. exact Busy. }
   have NoTrap:=MemoryProofSupportLayers.MemoryProofSupportLayers.no_trap_current q choices inputs initial k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs view Support History Window RawReset.
   have[Flush[PF Rest]]:=EXMemoryNormalPendingOwnerMinimalWait.EXMemoryNormalPendingOwnerMinimalWait.owner_context q choices inputs initial k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs view e id Initialize Along History NoTrap Entry Token Slot WB.
   have[Consume[Outer[NextEX[NextWB NextState]]]]:=EXMemoryPendingPartialControlStep.EXMemoryPendingPartialControlStep.owned_partial_response q choices inputs initial sample samples future k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs view e id Whole Initialize Along Run History Entry Token Slot WB State Partial PF Response.
   exact NextWB.
Qed.
Theorem accepted_partial_two_reference_false q' p1 i1 s1
 (next:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 states i1 s1)p2 i2 s2
 (last:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q'(ActualRegisterLane.ActualRegisterLane.lane_store next)=false /\
 MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q'(ActualRegisterLane.ActualRegisterLane.lane_store last)=false.
Proof.
 move=> Partial. split;first exact(accepted_next_reference_false q' p1 i1 s1 next).
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have Valid:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.actual_validity q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs view History.
 have NextValid:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_preserves_slot_validity choices(LoFormalExpr.LoFormalExpr.Cycle k)p1 older edge_inputs states i1 s1 view next k tokens Valid.
 exact(wb_none_next_reference_false choices p1 p2 states i1 s1 i2 s2 next last k.+1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)q' NextValid(accepted_partial_next_wb_none Partial)).
Qed.
End Accepted.
Print Assumptions accepted_next_reference_false.
Print Assumptions accepted_partial_next_wb_none.
Print Assumptions accepted_partial_two_reference_false.
End EXMemoryAcceptedNoEarlyReference.
