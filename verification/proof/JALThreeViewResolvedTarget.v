From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require JALRecordedFunctionModes JALActualResolvedTarget JALEXPacketOperands ReferenceJALImmediateValue ReferenceJALThreeViewFields ReferenceJALInstructionFields IssuePacketPCOwnerChain PC39ArithmeticViews IMWeakPCFrontier.
Module JALThreeViewResolvedTarget.









Lemma immediate_low32 word:DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_j(low 32 word)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_j word.
Proof.
 unfold DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_j,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_j_payload.
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low;reflexivity.
Qed.
Theorem actual_target choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::NutCoreModel.lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::NutCoreModel.lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 3 0 ->
 is_zero(Store.acc 33018%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 41782%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=low 39(LoFirrtl.addB_ext(Store.acc 7676%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))(Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))).
Proof.
 move=>History EvalMiddle EvalReference Owner Unit Selected.
 have Pattern:=ReferenceJALThreeViewFields.ReferenceJALThreeViewFields.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected.
 have[issue[enqueue[source[At[Earlier[Capture[Raw[Clear[PacketPC[Left Right]]]]]]]]]]:=JALEXPacketOperands.JALEXPacketOperands.same_owner_operands choices cycle states tokens stores previous inputs dut owner History Owner Pattern Unit.
 have[f Function]:=JALRecordedFunctionModes.JALRecordedFunctionModes.selected_three_view_function choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner History Owner Unit Selected.
 have Word:=ReferenceJALThreeViewFields.ReferenceJALThreeViewFields.selected_three_view_instruction choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected.
 have[_[_ Decode]]:=ReferenceJALInstructionFields.ReferenceJALInstructionFields.active_instruction reference Selected.
 have LowSame:low 32(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=low 32(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))by rewrite -Decode Word.
 have Imm:Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_j(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)).
 { rewrite(ReferenceJALImmediateValue.ReferenceJALImmediateValue.actual_immediate reference Selected)
 -(immediate_low32(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)))LowSame immediate_low32. reflexivity. }
 have PC:=IssuePacketPCOwnerChain.IssuePacketPCOwnerChain.same_owner_ex_pc choices cycle states tokens stores previous inputs dut owner issue History Owner At.
 have Width:size(Store.acc 8141%num issue)=39 by rewrite PacketPC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite(JALActualResolvedTarget.JALActualResolvedTarget.actual_target dut f Function)Left Right -Imm.
 apply PC39ArithmeticViews.PC39ArithmeticViews.low39_add_ext.
 rewrite(IMWeakPCFrontier.IMWeakPCFrontier.extension_low39 _ Width)PC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 39)).
 rewrite -Width low_size. reflexivity.
Qed.
Print Assumptions actual_target.
End JALThreeViewResolvedTarget.
