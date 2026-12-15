From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMInstructionFields CSRResetBubbles WBUInstructionContract GeneralCommitObservation MscratchInstructionFields.
Module ReferenceMInstructionThreeViews.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Theorem selected_three_view_instruction choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)op:
 is_zero(Store.acc(ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store v2))=false ->
 Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store v2)=low 32(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)).
Proof.
 move=>Active. have[Valid[_ Instruction]]:=ReferenceMInstructionFields.ReferenceMInstructionFields.active_instruction v2 op Active.
 have Enc:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2.
 have Consume:is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false.
 { case E:(is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)));last reflexivity.
   rewrite Enc E /= !andbF in Valid. discriminate Valid. }
 have WB:=WBUInstructionContract.WBUInstructionContract.wbu_instruction_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Consume.
 have Ref:=GeneralCommitObservation.reference_instruction_two_views_general choices p1 p2 s0 i1 s1 i2 s2 v1 v2.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store v2)=MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 7920%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)))in Ref.
 rewrite Instruction Ref WB MscratchInstructionFields.MscratchInstructionFields.checker_expression_low !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite(low_low _ (erefl true:64<=64))(low_low _ (erefl true:32<=32)).
 exact(low_low _ (erefl true:32<=64)).
Qed.
Theorem selected_three_view_indices choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)op:
 is_zero(Store.acc(ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store v2))=false ->
 Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store v2)=extract 19 15(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)) /\
 Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store v2)=extract 24 20(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)).
Proof.
 move=>Active. have Left:=ReferenceMInstructionFields.ReferenceMInstructionFields.source_field v2 op false Active. have Right:=ReferenceMInstructionFields.ReferenceMInstructionFields.source_field v2 op true Active.
 have Word:=selected_three_view_instruction choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2 op Active.
 rewrite Word(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 19 15 32 _ Logic.eq_refl)in Left.
 rewrite Word(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 24 20 32 _ Logic.eq_refl)in Right.
 exact(conj Left Right).
Qed.
Theorem selected_three_view_pattern choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)op:
 is_zero(Store.acc(ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store v2))=false ->
 MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)).
Proof.
 move=>Active. have Match:=ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.selected_pattern(ReferenceMInstructionFields.ReferenceMInstructionFields.row op)v2(ReferenceMInstructionFields.ReferenceMInstructionFields.member op)Active.
 have Word:=selected_three_view_instruction choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2 op Active.
 rewrite ReferenceMInstructionFields.ReferenceMInstructionFields.mask_identity ReferenceMInstructionFields.ReferenceMInstructionFields.literal_identity Word(low_low _ (leqnn 32))in Match.
 exact(ReferenceMInstructionFields.ReferenceMInstructionFields.pattern_from_low_match op _ Match).
Qed.
Print Assumptions selected_three_view_instruction.
Print Assumptions selected_three_view_indices.
Print Assumptions selected_three_view_pattern.
End ReferenceMInstructionThreeViews.
