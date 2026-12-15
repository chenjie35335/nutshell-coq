From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel DUTAdd64Cone.
From NutProof Require ReferenceJALThreeViewFields ReferenceJALRThreeViewFields JALRecordedBranchBit JALRRecordedBranchBit JumpALUInputValues DUTJumpPhysicalOutput ReferenceJumpLinkArithmetic AUIPCExactPCCompatibility.
Module JumpSelectedThreeViewLink.





Definition guard op:VarOrder.T:=match op with ReferenceJumpLinkArithmetic.ReferenceJumpLinkArithmetic.JAL=>33018%num|ReferenceJumpLinkArithmetic.ReferenceJumpLinkArithmetic.JALR=>32893%num end.
Theorem actual_selected_link choices cycle older i0 s0 i1 s1 i2 s2 tokens stores
 (ex:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (wb:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 s1)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)s1 i2 s2)owner op:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc(guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)=from_nat 3 0 ->
 Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=low 64(LoFirrtl.addB_ext(Store.acc 8601%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))(from_nat 3 4)) /\
 (Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=Store.acc(ReferenceJumpLinkArithmetic.ReferenceJumpLinkArithmetic.result_node op)(ActualRegisterLane.ActualRegisterLane.lane_store reference) <->
  low 64(Store.acc 8601%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=low 64(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))).
Proof.
 move=>History Evaluate Slot Active FU.
 have Valid:is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false.
 { destruct op;[exact(ReferenceJALInstructionFields.ReferenceJALInstructionFields.valid_instruction reference Active)|exact(ReferenceJALRInstructionFields.ReferenceJALRInstructionFields.valid_instruction reference Active)]. }
 have Enc:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ ex wb reference.
 have Consume:is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store ex))=false.
 { case E:(is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)));last reflexivity.
   rewrite Enc E /= !andbF in Valid. discriminate Valid. }
 have[InputWord InputPC]:=JumpALUInputValues.JumpALUInputValues.actual_inputs ex.
 have Function:extract 4 4(Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store ex))=[::true].
 { destruct op.
   - have Pattern:=ReferenceJALThreeViewFields.ReferenceJALThreeViewFields.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ ex wb reference Active.
     exact(JALRecordedBranchBit.JALRecordedBranchBit.same_owner_ex_bit choices cycle s0 tokens stores older i0 ex owner History Slot Pattern FU).
   - have Pattern:=ReferenceJALRThreeViewFields.ReferenceJALRThreeViewFields.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ ex wb reference Active.
     exact(JALRRecordedBranchBit.JALRRecordedBranchBit.same_owner_ex_bit choices cycle s0 tokens stores older i0 ex owner History Slot Pattern FU). }
 have Bits:extract 1 0(Store.acc 41615%num(ActualRegisterLane.ActualRegisterLane.lane_store ex))=[::true;true].
 { rewrite InputWord ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -(@low_as_extract 2 _ Logic.eq_refl)(low_low _ (Logic.eq_refl true:2<= 64)).
   destruct op.
   - exact(JALPatternBits.JALPatternBits.pattern_low2 _(ReferenceJALThreeViewFields.ReferenceJALThreeViewFields.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ ex wb reference Active)).
   - exact(JALRPatternBits.JALRPatternBits.pattern_low2 _(ReferenceJALRThreeViewFields.ReferenceJALRThreeViewFields.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ ex wb reference Active)). }
 have DUT:=DUTJumpPhysicalOutput.DUTJumpPhysicalOutput.actual_link ex Function Bits.
 have PC:=PCPipelineObservation.PCPipelineObservation.ex_pc_to_checker_three_views choices _ _ _ _ _ _ _ _ _ _ ex wb reference Consume.
 rewrite InputPC -PC in DUT.
 have[RunPrevious[RunInputs Run0]]:=CheckerPastALUWriteback.CheckerPastALUWriteback.history_run _ _ _ _ _ History.
 have[before[after[BeforeRoot[AfterRoot Carry]]]]:=ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.pipe_two_real_cycles choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)RunPrevious RunInputs s0 i1 s1 Run0 Evaluate.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex)in BeforeRoot. inversion BeforeRoot;subst before.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root wb)in AfterRoot. inversion AfterRoot;subst after.
 have[CapturedFU _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)older i0 s0 i1 s1 ex wb Consume.
 have Selected:Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=from_nat 3 0 by rewrite CapturedFU FU.
 have[state[Root Data]]:=WBUALUContract.wbu_alu_successful_evaluation choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 false s1 Evaluate.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root wb)in Root. inversion Root;subst state.
 have WBData:Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=low 64(LoFirrtl.addB_ext(Store.acc 8601%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))(from_nat 3 4)).
 { rewrite(Data Selected)(Carry Consume)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent DUT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact(low_low _ (leqnn 64)). }
 split;first exact WBData.
 rewrite WBData(ReferenceJumpLinkArithmetic.ReferenceJumpLinkArithmetic.actual_value reference op).
 rewrite(AUIPCThreeViewArithmeticBridge.AUIPCThreeViewArithmeticBridge.equal64_iff _ _ (size_low 64 _)(size_low 64 _)).
 rewrite !dut_add64_modular_value.
 rewrite(AUIPCExactPCCompatibility.AUIPCExactPCCompatibility.add_mod_cancel _ _ _ (2^64)%Z ltac:(discriminate)).
 rewrite(AUIPCThreeViewArithmeticBridge.AUIPCThreeViewArithmeticBridge.equal64_iff _ _ (size_low 64 _)(size_low 64 _)).
 rewrite -(@to_Zpos_mod_pow2(Store.acc 8601%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))64)
 -(@to_Zpos_mod_pow2(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))64).
 reflexivity.
Qed.
Print Assumptions actual_selected_link.
End JumpSelectedThreeViewLink.
