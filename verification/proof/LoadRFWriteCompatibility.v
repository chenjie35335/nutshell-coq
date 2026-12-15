From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require Import ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require MisaRFWriteCompatibility CSRRFTrackedActiveOwner CheckerLDReferenceEffect ReferenceLDDataShape LoadReceiptLDOffsetPrefix ReferenceInstructionNormalization RFPendingEffect RFPhaseCorrespondence ActualReferenceReset PipelineResetCoherence.
Module LoadRFWriteCompatibility.











Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Lemma checker_active {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 28347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Active.
 have Pattern:=LoadReceiptLDOffsetPrefix.LoadReceiptLDOffsetPrefix.selected_ld_pattern view Active.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 change(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)then from_nat 32 19 else Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode.
 case Valid:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Decode;last exact Valid.
 rewrite Decode in Pattern. vm_compute in Pattern. discriminate Pattern.
Qed.
Theorem selected_owner_reset choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 28347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists owner,NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner /\is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true.
Proof.
 move=>Evaluate Selected. have Valid:=checker_active after Selected.
 have[owner Slot]:=CSRRFTrackedActiveOwner.CSRRFTrackedActiveOwner.active_checker_owner choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate Valid.
 exists owner. split;first exact Slot.
 have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0 before.
 change((if is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some owner)in Slot.
 rewrite CheckerReset in Slot. destruct(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)));first reflexivity. discriminate Slot.
Qed.
Definition dut_selected p before:=~~is_zero(Store.acc 8029%num before)&&(Store.acc 8027%num before==from_nat 5(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p)).
Definition reference_selected p after:=~~is_zero(Store.acc 28449%num after)&&(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==to_nat(Store.acc 15936%num after)).
Definition lane_criterion before after p:=
 NutProof.MisaRFWriteCompatibility.MisaRFWriteCompatibility.compatible(Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)before)(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8025%num before))
 (low 64(NutProof.ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc 28509%num after)(Store.acc 24316%num after)))
 (dut_selected p before)(reference_selected p after)(is_zero(Store.acc 1297%num after)).
Theorem actual_lane_iff choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)p d:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 28347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->List.In d NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p=NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d) ->
 (Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) <->
 lane_criterion(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)p).
Proof.
 move=>Evaluate Selected IH DMember RMember Index.
 have Valid:=checker_active after Selected.
 have[owner[Slot NoReset]]:=selected_owner_reset choices k older i0 s0 i1 s1 tokens stores events Ledger before after Evaluate Selected.
 have Previous:=IH NoReset p d DMember RMember Index.
 have RLane:=lane_member d RMember.
 have Width:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_next_width(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0 before RLane.
 have DWidth:size(Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=64 by rewrite Previous Width.
 have Carry:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_two_views(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after RLane.
 have Update:=NutProof.CheckerLDReferenceEffect.CheckerLDReferenceEffect.actual_next_lane after d Selected RMember.
 unfold NutProof.CheckerLDReferenceEffect.CheckerLDReferenceEffect.update in Update.
 rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal after)Valid -Index in Update.
 have Layout:NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset p=8144%num /\NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_enable p=8029%num /\NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p=8027%num /\NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_data p=8025%num.
 { unfold NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes in DMember. apply List.in_map_iff in DMember as[iw[Same Member]]. subst p. destruct iw;repeat split;reflexivity. }
 destruct Layout as[ResetWire[EnableWire[DestinationWire DataWire]]].
 have Next:=RFPendingEffect.RFPendingEffect.actual_next p before DMember.
 unfold RFPendingEffect.RFPendingEffect.next_value in Next.
 rewrite ResetWire(ActualReferenceReset.ActualReferenceReset.physical_reset_equal before)NoReset EnableWire DestinationWire DataWire(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ DWidth)in Next.
 rewrite(DUTRFSharedRegisterView.DUTRFSharedRegisterView.lane_current_two_views p choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after DMember)Next Update Carry -Previous.
 have Low:low 64(Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before) by rewrite -DWidth low_size.
 rewrite Low.
 have Choose:
 (if is_zero(Store.acc 8029%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)
 else if Store.acc 8027%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)==from_nat 5(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p)then firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8025%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))else Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=
 (if dut_selected p(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)then firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8025%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))else Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
 { unfold dut_selected. case:(is_zero(Store.acc 8029%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)));case:(Store.acc 8027%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)==from_nat 5(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p));reflexivity. }
 rewrite Choose. exact(NutProof.MisaRFWriteCompatibility.MisaRFWriteCompatibility.update_iff _ _ _ _ _ _).
Qed.
Print Assumptions actual_lane_iff.
End LoadRFWriteCompatibility.
