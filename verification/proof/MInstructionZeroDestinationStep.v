From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MInstructionLedgerFUCause MInstructionFU3WriteDisabled MInstructionSelectedWritebackDirectBefore MInstructionFaultWBHold RFPhaseMInstructionWritebackLocalStep CheckerMInstructionReferenceEffect ActualReferenceReset RFPhaseCorrespondence.
Module MInstructionZeroDestinationStep.










Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Definition no_update(store:Store.t):Prop:=Store.acc 8027%num store=from_nat 5 0 \/Store.acc 8029%num store=[::false].
Theorem selected_zero_controls choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)op:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 5 0 ->no_update(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before).
Proof.
 move=>Evaluate Active Zero.
 have[owner[enqueue[source[Slot[Earlier[Capture[Pattern[Value Clear]]]]]]]]:=MInstructionLedgerFUCause.MInstructionLedgerFUCause.selected_capture_fu choices k older i0 s0 i1 s1 tokens stores events Ledger before after op Evaluate Active.
 case Fault:(is_zero(Store.acc 50659%num source))in Value.
 - have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
   have Result:=MInstructionSelectedWritebackDirectBefore.MInstructionSelectedWritebackDirectBefore.same_owner_selected_direct_before choices k older i0 s0 i1 s1 tokens stores History before after op owner Evaluate Slot Active Value.
   destruct Result as[issue Result].
   destruct Result as[cycle Result].
   destruct Result as[previous Result].
   destruct Result as[a0 Result].
   destruct Result as[t0 Result].
   destruct Result as[a1 Result].
   destruct Result as[slots Result].
   destruct Result as[origin Result].
   destruct Result as[ex_view Result].
   destruct Result as[mid_view Result].
   destruct Result as[Ignored0 Result].
   destruct Result as[Ignored1 Result].
   destruct Result as[Ignored2 Result].
   destruct Result as[Ignored3 Result].
   destruct Result as[Ignored4 Result].
   destruct Result as[Ignored5 Result].
   destruct Result as[Ignored6 Result].
   destruct Result as[Ignored7 Result].
   destruct Result as[Ignored8 Result].
   destruct Result as[Ignored9 Result].
   have RD:=proj1 Result. left. by rewrite RD Zero.
 - have[enq[src[Old[Captured[Raw[Faulted Disabled]]]]]]:=MInstructionFU3WriteDisabled.MInstructionFU3WriteDisabled.selected_fu3_wb_disabled choices k older i0 s0 i1 s1 tokens stores events Ledger before after op owner Evaluate Slot Active Value.
   right;exact Disabled.
Qed.
Theorem no_update_rf_transition {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 no_update(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->forall p,List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then
 firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))else from_nat 64 0.
Proof.
 move=>[Zero|Disabled]p Member;last exact(MInstructionFaultWBHold.MInstructionFaultWBHold.disabled_wb_rf_transition view Disabled p Member).
 have Check:all(fun p=>NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p!=0)NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes=true by vm_compute.
 have Nonzero:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member.
 have Width:size(from_nat 5 0)=5 by rewrite size_from_nat.
 have Different:(from_nat 5 0==from_nat 5(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p))=false.
 { rewrite(NutProof.RFPhaseMInstructionWritebackLocalStep.RFPhaseMInstructionWritebackLocalStep.destination_match _ _ Width(NutProof.RFPhaseMInstructionWritebackLocalStep.RFPhaseMInstructionWritebackLocalStep.lane_bound p Member)). exact(negbTE Nonzero). }
 have Destination:NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p=8027%num.
 { unfold NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes in Member. apply List.in_map_iff in Member as[iw[Same In]]. subst p. destruct iw. reflexivity. }
 rewrite(RFPendingEffect.RFPendingEffect.actual_next p view Member).
 unfold RFPendingEffect.RFPendingEffect.next_value.
 rewrite Destination Zero Different.
 destruct(is_zero(Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))),
 (is_zero(Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_enable p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
(* All13 M operations, both actual FU2/FU3 branches. Arithmetic values never
   enter this proof: rd0 cannot select any physical nonzero lane. *)
Theorem zero_destination_step choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)op owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 5 0 ->
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
Proof.
 move=>Evaluate Slot Active Zero Reset IH.
 have Controls:=selected_zero_controls choices k older i0 s0 i1 s1 tokens stores events Ledger before after op Evaluate Active Zero.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin _ _ _ _ _ _ Later.
 have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ before.
 have NoReset:is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true.
 { change((if is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some owner)in Slot.
   rewrite CheckerReset in Slot. destruct(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)));first reflexivity. discriminate Slot. }
 have Related:=IH NoReset.
 have Ref:=CheckerMInstructionReferenceEffect.CheckerMInstructionReferenceEffect.same_owner_reference_effect op choices k.+1 s1 _ _ Origin s0 i1 after owner Slot Active.
 destruct Ref as[issue[At[Earlier[Instruction Updates]]]].
 move=>p d DMember RMember Index.
 have Previous:=Related p d DMember RMember Index.
 have RLane:=lane_member d RMember.
 have Width:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_next_width(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0 before RLane.
 have DWidth:size(Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=64 by rewrite Previous.
 have Carry:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_two_views(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after RLane.
 have Check:all(fun p=>NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p!=0)NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes=true by vm_compute.
 have Nonzero:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check DMember.
 have TargetZero:to_nat(Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=0 by rewrite Zero.
 have Update:=Updates d RMember.
 unfold CheckerMInstructionReferenceEffect.CheckerMInstructionReferenceEffect.update in Update.
 rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal after)Reset -Index TargetZero(negbTE Nonzero)in Update.
 have Hold:=no_update_rf_transition before Controls p DMember.
 have PhysicalReset:=ActualReferenceReset.ActualReferenceReset.physical_reset_equal before.
 have LaneReset:NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset p=8144%num.
 { unfold NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes in DMember. apply List.in_map_iff in DMember as[iw[Same Member]]. subst p. destruct iw. reflexivity. }
 rewrite LaneReset PhysicalReset NoReset(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ DWidth)in Hold.
 rewrite(DUTRFSharedRegisterView.DUTRFSharedRegisterView.lane_current_two_views p choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after DMember)Hold Update Carry -Previous.
 by rewrite -DWidth low_size.
Qed.
End MInstructionZeroDestinationStep.
