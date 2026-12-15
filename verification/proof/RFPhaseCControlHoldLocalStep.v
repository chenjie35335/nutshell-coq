From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseCorrespondence ActualReferenceReset.
From NutProof Require ReferenceCControlRFHold CheckerCControlZeroWritebackDestination.
Module RFPhaseCControlHoldLocalStep.
Lemma lanes_nonzero:all(fun p=>from_nat 5(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p)!=zeros 5)DUTRFSharedMetadata.DUTRFSharedMetadata.lanes=true.
Proof. vm_compute;reflexivity. Qed.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem normal_step choices k older i0 s0 i1 s1 tokens stores events
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1) owner op :
 op<>CControlCaptureDecode.CControlCaptureDecode.O.CJALR ->ledger_history choices k s0 tokens stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc (IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true -> RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
Proof.
 move=>NoLink History Evaluate Slot Active Reset IH.
 have TargetZero:=CheckerCControlZeroWritebackDestination.CheckerCControlZeroWritebackDestination.actual_zero choices k older i0 s0 i1 s1 tokens stores events History before after owner op NoLink Evaluate Slot Active.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after History Evaluate.
 have Origin0:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events History.
 have Origin1:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin _ _ _ _ _ _ Later.
 have [Next0 _]:=checker_owned_effect choices k s0 tokens stores Origin0 older i0 before.
 have [Next1 _]:=checker_owned_effect _ _ _ _ _ Origin1 s0 i1 after.
 move=>p d DMember RMember Index.
 have RLane:=lane_member d RMember.
 have RefCarry:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_two_views (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after RLane.
 have RefWidth:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_width (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after RLane.
 have Hold:=Next1 d RMember.
 unfold owned_transition in Hold. rewrite (ActualReferenceReset.ActualReferenceReset.reference_reset_equal after) Reset Slot in Hold.
 unfold effect in Hold. rewrite(ReferenceCControlRFHold.ReferenceCControlRFHold.actual_row_effect after op _ _ NoLink Active)in Hold.
 rewrite -RefWidth low_size in Hold.
 rewrite Hold RefCarry.
 rewrite (DUTRFSharedRegisterView.DUTRFSharedRegisterView.lane_current_two_views p choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after DMember)(RFPendingEffect.RFPendingEffect.actual_next p before DMember).
 have [PhysicalReset CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ before.
 case OldReset:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))).
 - have Nonzero:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ lanes_nonzero DMember.
   have NonMatch:(zeros 5==from_nat 5(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p))=false.
   { rewrite eq_sym. exact(negbTE Nonzero). }
   have Related:=IH OldReset p d DMember RMember Index.
   have Width:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_next_width (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d) choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0 before RLane.
   unfold DUTRFSharedMetadata.DUTRFSharedMetadata.lanes in DMember.
   apply List.in_map_iff in DMember as[iw[Same Member]]. subst p. destruct iw.
   unfold RFPendingEffect.RFPendingEffect.next_value. cbn[DUTRFSharedMetadata.DUTRFSharedMetadata.lane ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_enable].
   rewrite PhysicalReset OldReset TargetZero NonMatch.
   destruct(is_zero(Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store before)));rewrite Related;
   exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width).
 - have RefZero:=Next0 d RMember. unfold owned_transition in RefZero.
   rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal before)OldReset in RefZero.
   unfold DUTRFSharedMetadata.DUTRFSharedMetadata.lanes in DMember.
   apply List.in_map_iff in DMember as[iw[Same Member]]. subst p. destruct iw.
   unfold RFPendingEffect.RFPendingEffect.next_value. cbn[ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset].
   rewrite PhysicalReset OldReset RefZero. reflexivity.
Qed.
End RFPhaseCControlHoldLocalStep.
