From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CommitPCContract ReferenceArchitecturalPCStep ReferenceArchitecturalPCBindings RFPhaseCorrespondence JALNormalRFCompatibility JALRNormalRFCompatibility JALRFWriteCompatibility JALRRFWriteCompatibility PipelineResetCoherence EXWBCheckerTokenHistory ActualRegisterLane ParameterizedRFTransitionCone.
Module JumpPCRFJointFrontier.














Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* A pre-state mutual invariant: WB is the NEXT checker instruction, so it
   corresponds to reference NEXT PC9699, not reference current PC14718.
   This is an induction state component. It is not an environment condition.
   Its preservation requires the actual architectural instruction-owner debt
   maintained across IBF halfword/carry and redirects. *)
Definition frontier {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(tokens:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens):Prop:=
 forall owner,NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner ->
 low 64(NutProof.CommitPCContract.CommitPCContract.pc_sign_extension39(Store.acc 7919%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=
 low 64(Store.acc 9699%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Definition joint {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(tokens:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens):Prop:=
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) /\frontier view tokens.
Theorem initialize choices reset_inputs initial k inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states):
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 joint view NutProof.EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens.
Proof.
 move=>Init Eval. split.
 - move=>_. exact(NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.first_evaluation_relation choices reset_inputs initial k inputs states view Init Eval).
 - move=>owner Slot. discriminate Slot.
Qed.
Theorem consume_pc choices p0 p1 older i0 s0 i1 s1 tokens owner
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 frontier before tokens ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner ->
 low 64(Store.acc 8601%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=low 64(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 move=>Frontier Slot.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 9699%num 64 8903%num NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_prefix NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_split NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_after NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.pending_frame.
 rewrite(NutProof.CommitPCContract.CommitPCContract.checker_pc_two_views choices p0 p1 older i0 s0 i1 s1 before after)
  (ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.actual_pc after)Carry(low_low _ (leqnn 64)).
 exact(Frontier owner Slot).
Qed.
Theorem normal_jal_lane choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)p d:
 joint before tokens ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 33018%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 0 ->
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->List.In d NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p=NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d) ->
 (Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) <->
 (if (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==to_nat(Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))) && is_zero(Store.acc 33088%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))then
 low 64(LoFirrtl.addB_ext(Store.acc 8601%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))(from_nat 3 4))=Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)else True)).
Proof.
 move=>[Previous Frontier] Eval Selected Unit Reset PMember DMember Index.
 have[owner[Slot NoReset]]:=JALRFWriteCompatibility.JALRFWriteCompatibility.selected_owner_reset choices k older i0 s0 i1 s1 tokens stores events Ledger before after Eval Selected.
 have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0 before.
 change((if is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some owner)in Slot.
 rewrite CheckerReset NoReset in Slot.
 have PCMatch:=consume_pc choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 tokens owner before after Frontier Slot.
 have Exact:=JALNormalRFCompatibility.JALNormalRFCompatibility.actual_lane_iff choices k older i0 s0 i1 s1 tokens stores events Ledger before after p d Eval Selected Unit Reset Previous PMember DMember Index.
 rewrite Exact /JALNormalRFCompatibility.JALNormalRFCompatibility.lane_condition.
 case:(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==to_nat(Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)));last reflexivity.
 case:(is_zero(Store.acc 33088%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)));first reflexivity.
 split;move=>_;[exact I|exact PCMatch].
Qed.
Theorem normal_jalr_lane choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)p d:
 joint before tokens ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 32893%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 0 ->
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->List.In d NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p=NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d) ->
 (Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) <->
 (if (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==to_nat(Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))) && is_zero(Store.acc 32968%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))then
 low 64(LoFirrtl.addB_ext(Store.acc 8601%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))(from_nat 3 4))=Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)else True)).
Proof.
 move=>[Previous Frontier] Eval Selected Unit Reset PMember DMember Index.
 have[owner[Slot NoReset]]:=JALRRFWriteCompatibility.JALRRFWriteCompatibility.selected_owner_reset choices k older i0 s0 i1 s1 tokens stores events Ledger before after Eval Selected.
 have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0 before.
 change((if is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some owner)in Slot.
 rewrite CheckerReset NoReset in Slot.
 have PCMatch:=consume_pc choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 tokens owner before after Frontier Slot.
 have Exact:=JALRNormalRFCompatibility.JALRNormalRFCompatibility.actual_lane_iff choices k older i0 s0 i1 s1 tokens stores events Ledger before after p d Eval Selected Unit Reset Previous PMember DMember Index.
 rewrite Exact /JALRNormalRFCompatibility.JALRNormalRFCompatibility.lane_condition.
 case:(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==to_nat(Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)));last reflexivity.
 case:(is_zero(Store.acc 32968%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)));first reflexivity.
 split;move=>_;[exact I|exact PCMatch].
Qed.
Print Assumptions normal_jalr_lane.
End JumpPCRFJointFrontier.
