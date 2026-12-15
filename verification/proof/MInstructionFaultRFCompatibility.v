From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MInstructionFaultWBHold RFPhaseMixedMAllComparisonTrace RFPhaseCorrespondence ActualReferenceReset CheckerMInstructionReferenceEffect ReferenceMInstructionFields.
Module MInstructionFaultRFCompatibility.












Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
(* The criterion is a conclusion about actual values, never a run assumption.
   In the normal reset branch only the selected target can disagree; in the
   reference reset branch its actual zero update is retained explicitly. *)
Definition lane_criterion op before after p :=
 if is_zero(Store.acc 1297%num after)then
 ((NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==to_nat(Store.acc 15936%num after))=true ->
  Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)before=low 64(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.data op)after))
 else Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)before=from_nat 64 0.
Theorem zero_destination_criterion op before after:
 is_zero(Store.acc 1297%num after)=true ->
 to_nat(Store.acc 15936%num after)=0 ->
 forall p,List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->lane_criterion op before after p.
Proof.
 move=>Reset Destination p Member.
 have Check:all(fun p=>NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p!=0)NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes=true by vm_compute.
 have Nonzero:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member.
 unfold lane_criterion. rewrite Reset Destination(negbTE Nonzero).
 move=>Impossible. discriminate Impossible.
Qed.
Theorem disabled_lane_iff choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)op owner p d:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 Store.acc 8029%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->List.In d NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p=NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d) ->
 (Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=
 Store.acc(NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) <->
 lane_criterion op(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)p).
Proof.
 move=>Evaluate Slot Active IH Disabled DMember RMember Index.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin _ _ _ _ _ _ Later.
 have [_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ before.
 have NoReset:is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true.
 { change((if is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some owner)in Slot.
   rewrite CheckerReset in Slot. destruct(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)));first reflexivity. discriminate Slot. }
 have Previous:=IH NoReset p d DMember RMember Index.
 have RLane:=lane_member d RMember.
 have Width:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_next_width(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0 before RLane.
 have DWidth:size(Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=64 by rewrite Previous.
 have Carry:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_two_views(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after RLane.
 have Ref:=CheckerMInstructionReferenceEffect.CheckerMInstructionReferenceEffect.same_owner_reference_effect op choices k.+1 s1 _ _ Origin s0 i1 after owner Slot Active.
 destruct Ref as[issue[At[Earlier[Instruction Updates]]]].
 have Update:=Updates d RMember.
 unfold CheckerMInstructionReferenceEffect.CheckerMInstructionReferenceEffect.update in Update.
 rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal after)-Index in Update.
 have Hold:=NutProof.MInstructionFaultWBHold.MInstructionFaultWBHold.disabled_wb_rf_transition before Disabled p DMember.
 have PhysicalReset:=ActualReferenceReset.ActualReferenceReset.physical_reset_equal before.
 have LaneReset:NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset p=8144%num.
 { unfold NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes in DMember. apply List.in_map_iff in DMember as[iw[Same Member]]. subst p. destruct iw. reflexivity. }
 rewrite LaneReset PhysicalReset NoReset(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ DWidth)in Hold.
 rewrite(DUTRFSharedRegisterView.DUTRFSharedRegisterView.lane_current_two_views p choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after DMember)Hold Update.
 rewrite Carry -Previous.
 unfold lane_criterion. cbn[ReferenceMInstructionRowEffect.ReferenceMInstructionRowEffect.selected_data].
 have Low:low 64(Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before) by rewrite -DWidth low_size.
 rewrite Low.
 case Reset:(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)));last reflexivity.
 case Match:(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==to_nat(Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))).
 - split.
   + move=>Equal _. exact Equal.
   + move=>Compatible. exact(Compatible Logic.eq_refl).
 - split.
   + move=>_ Impossible. discriminate Impossible.
   + move=>_. reflexivity.
Qed.
(* supported only supplies the already-proved prefix IH. The present fault
   edge need not be admitted into the normal-M support policy. *)
Theorem supported_selected_fault_iff choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)op:
 NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.allowed Ledger ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists owner issue enqueue source,
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner /\
 stores owner=Some issue /\enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 Store.acc 8378%num issue=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source) /\
 (is_zero(Store.acc 50659%num source)=false ->
 (RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after) <->
 forall p d,List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->List.In d NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p=NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d) ->
 lane_criterion op(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)p)).
Proof.
 move=>Supported Evaluate Active.
 have[owner[issue[enqueue[source[Slot[At[Earlier[Capture[Word Controls]]]]]]]]]:=
 NutProof.MInstructionFaultWBHold.MInstructionFaultWBHold.selected_fault_wb_hold choices k older i0 s0 i1 s1 tokens stores events Ledger before after op Evaluate Active.
 have IH:=NutProof.RFPhaseMixedMAllComparisonTrace.RFPhaseMixedMAllComparisonTrace.ledger_phase_relation choices k s0 tokens stores events Ledger Supported older i0 before.
 exists owner,issue,enqueue,source.
 split;first exact Slot. split;first exact At. split;first exact Earlier. split;first exact Capture. split;first exact Word.
 move=>Fault. have[_[_[_[_[Disabled Holds]]]]]:=Controls Fault.
 split.
 - move=>Related p d DMember RMember Index.
   exact(proj1(disabled_lane_iff choices k older i0 s0 i1 s1 tokens stores events Ledger before after op owner p d Evaluate Slot Active IH Disabled DMember RMember Index)(Related p d DMember RMember Index)).
 - move=>Compatible p d DMember RMember Index.
   exact(proj2(disabled_lane_iff choices k older i0 s0 i1 s1 tokens stores events Ledger before after op owner p d Evaluate Slot Active IH Disabled DMember RMember Index)(Compatible p d DMember RMember Index)).
Qed.
End MInstructionFaultRFCompatibility.
