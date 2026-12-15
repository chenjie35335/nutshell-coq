From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseCorrespondence ActualReferenceReset CheckerCompressedLoadReferenceEffect ReferenceCompressedLoadDestination.
Module CompressedLoadRFWritebackLocalStep.

Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma lane_bound p : List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes -> ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p < 32.
Proof.
 intro Member. have Check:all(fun p=>ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p < 32)DUTRFSharedMetadata.DUTRFSharedMetadata.lanes=true by vm_compute.
 exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member).
Qed.
Lemma destination_match word index : size word=5 -> index < 32 ->
 (word==from_nat 5 index)=(index==to_nat word).
Proof.
 move=>Width Bound. have Sizes:size word=size(from_nat 5 index) by rewrite size_from_nat Width.
 rewrite -(to_nat_inj_ss Sizes) (@to_nat_from_nat_bounded 5 index Bound) eq_sym. reflexivity.
Qed.
Theorem load_step choices k older i0 s0 i1 s1 tokens stores events
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner op :
 ledger_history choices k s0 tokens stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false ->
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true -> RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] ->
 Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=Store.acc(CheckerCompressedLoadReferenceEffect.CheckerCompressedLoadReferenceEffect.destination op)(ActualRegisterLane.ActualRegisterLane.lane_store after) ->
 Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceCompressedLoadDataShape.ReferenceCompressedLoadDataShape.leaf op)(ActualRegisterLane.ActualRegisterLane.lane_store after)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
Proof.
 move=>History Evaluate Slot Load Active Reset IH Write Destination Data.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after History Evaluate.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin _ _ _ _ _ _ Later.
 have [_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ before.
 have NoReset:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true.
 { change((if is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store before))then EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some owner)in Slot.
   rewrite CheckerReset in Slot. destruct(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before)));first reflexivity. discriminate Slot. }
 have Related:=IH NoReset.
 move=>p d DMember RMember Index.
 have Previous:=Related p d DMember RMember Index.
 have Carry:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_two_views(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after(lane_member d RMember).
 have Update:=CheckerCompressedLoadReferenceEffect.CheckerCompressedLoadReferenceEffect.actual_next_lane after op d Load Active RMember.
 have[Valid _]:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.active_instruction after op Active.
 unfold CheckerCompressedLoadReferenceEffect.CheckerCompressedLoadReferenceEffect.update in Update.
 rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal after)Reset Valid -Index in Update.
 have RD:=ReferenceCompressedLoadDestination.ReferenceCompressedLoadDestination.actual_destination after op Load Active.
 have Width:size(Store.acc(CheckerCompressedLoadReferenceEffect.CheckerCompressedLoadReferenceEffect.destination op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=5 by rewrite RD;exact(CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination_size op _).
 have Match:=destination_match _ (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p) Width(lane_bound p DMember).
 rewrite Update (DUTRFSharedRegisterView.DUTRFSharedRegisterView.lane_current_two_views p choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after DMember)(RFPendingEffect.RFPendingEffect.actual_next p before DMember).
 have PhysicalReset:=ActualReferenceReset.ActualReferenceReset.physical_reset_equal before.
 unfold DUTRFSharedMetadata.DUTRFSharedMetadata.lanes in DMember.
 apply List.in_map_iff in DMember as[iw[Same Member]]. subst p. destruct iw.
 unfold RFPendingEffect.RFPendingEffect.next_value. cbn[ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_enable ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_data].
 rewrite PhysicalReset NoReset Write Destination Data Match Previous -Carry !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite(low_low _ (erefl true:64<=64)). reflexivity.
Qed.
End CompressedLoadRFWritebackLocalStep.
