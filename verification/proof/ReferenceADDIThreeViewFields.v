From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceADDISourceIndex ReferenceADDIInstructionFields ReferenceADDIGuardExclusion CSRResetBubbles WBUInstructionContract GeneralCommitObservation MscratchInstructionFields ADDIInstructionClassDecode DUTBitwiseFunctionSelection DecoderMaskProjection.
Module ReferenceADDIThreeViewFields.







Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env firrtl.LoCircuit.LoCircuit.reg_ids.
Theorem selected_three_view_instruction choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 is_zero(Store.acc 34651%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2))=false ->
 is_zero(Store.acc 41233%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2))=false ->
 Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2)=low 32(Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)).
Proof.
 move=>Active Accept. have[Valid Instruction]:=NutProof.ReferenceADDIInstructionFields.ReferenceADDIInstructionFields.active_instruction v2 Active Accept.
 have Enc:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2.
 have Consume:is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))=false.
 { case E:(is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));last reflexivity.
   rewrite Enc E /= !andbF in Valid. discriminate Valid. }
 have WB:=WBUInstructionContract.WBUInstructionContract.wbu_instruction_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Consume.
 have Ref:=GeneralCommitObservation.reference_instruction_two_views_general choices p1 p2 s0 i1 s1 i2 s2 v1 v2.
 change(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2)=MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 7920%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)))in Ref.
 rewrite Instruction Ref WB MscratchInstructionFields.MscratchInstructionFields.checker_expression_low !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite(low_low _ (erefl true:64<=64))(low_low _ (erefl true:32<=32)).
 exact(low_low _ (erefl true:32<=64)).
Qed.
Theorem selected_three_view_indices choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 is_zero(Store.acc 34651%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2))=false ->
 is_zero(Store.acc 41233%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2))=false ->
 Store.acc 21679%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2)=extract 19 15(Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)).
Proof.
 move=>Active Accept. have Left:=ReferenceADDISourceIndex.ReferenceADDISourceIndex.actual_index v2 Active.
 have Word:=selected_three_view_instruction choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2 Active Accept.
 rewrite Word(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 19 15 32 _ Logic.eq_refl)in Left. exact Left.
Qed.
Lemma pattern_from_low_match word:
 andB(low 32 word)(NutProof.ReferenceADDIGuardExclusion.ReferenceADDIGuardExclusion.mask32 NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34651)=NutProof.ReferenceADDIGuardExclusion.ReferenceADDIGuardExclusion.literal32 NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34651 ->NutProof.ADDIInstructionClassDecode.ADDIInstructionClassDecode.pattern word.
Proof.
 move=>Match.
 have Mask:NutProof.ADDIInstructionClassDecode.ADDIInstructionClassDecode.mask=zext 32(NutProof.ReferenceADDIGuardExclusion.ReferenceADDIGuardExclusion.mask32 NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34651)by vm_compute.
 have LowMask:low 64 NutProof.ADDIInstructionClassDecode.ADDIInstructionClassDecode.mask=NutProof.ADDIInstructionClassDecode.ADDIInstructionClassDecode.mask by vm_compute.
 have Literal:NutProof.ADDIInstructionClassDecode.ADDIInstructionClassDecode.literal=zext 32(NutProof.ReferenceADDIGuardExclusion.ReferenceADDIGuardExclusion.literal32 NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34651)by vm_compute.
 have Width:size(NutProof.ReferenceADDIGuardExclusion.ReferenceADDIGuardExclusion.mask32 NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34651)=32 by vm_compute.
 apply/eqP. rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB LowMask Mask.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 word(NutProof.ReferenceADDIGuardExclusion.ReferenceADDIGuardExclusion.mask32 NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34651)Width)Match -Literal.
 reflexivity.
Qed.
Theorem selected_three_view_pattern choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 is_zero(Store.acc 34651%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2))=false ->
 is_zero(Store.acc 41233%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2))=false ->
 NutProof.ADDIInstructionClassDecode.ADDIInstructionClassDecode.pattern(Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)).
Proof.
 move=>Active Accept. have Match:=NutProof.ReferenceADDIGuardExclusion.ReferenceADDIGuardExclusion.selected_pattern NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34651 v2 NutProof.ReferenceADDIGuardExclusion.ReferenceADDIGuardExclusion.selected_member Active.
 have Word:=selected_three_view_instruction choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2 Active Accept.
 rewrite Word(low_low _ (erefl true:32<=32))in Match. exact(pattern_from_low_match _ Match).
Qed.
Print Assumptions selected_three_view_instruction.
Print Assumptions selected_three_view_indices.
Print Assumptions selected_three_view_pattern.
End ReferenceADDIThreeViewFields.
