From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUMultiplierRecordedControl ReferenceMInstructionFields WBUControlFields DUTIssueControlContract CSRResetBubbles MscratchPhaseControl EffectiveWriteIntent MDURequestControl.
Module MInstructionActualRequest.





Section Views.
Context choices cycle previous inputs states middle_inputs middle_states reference_inputs reference_states
 (dut:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states).
Lemma actual_request tokens stores owner op:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle)=from_nat 3 2 ->is_zero(Store.acc 41551%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut))=false.
Proof.
 move=>History Owner Active WBFU.
 have[Valid _]:=NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.active_instruction reference op Active.
 have Enc:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ dut middle reference.
 have Consume:is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut))=false.
 { case E:(is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)));last reflexivity.
   rewrite Enc E /= !andbF in Valid. discriminate Valid. }
 have Flush:is_zero(Store.acc 8320%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut))=true.
 { case E:(is_zero(Store.acc 8320%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)));first reflexivity.
   rewrite Enc E /= !andbF in Valid. discriminate Valid. }
 have Live:=MDUMultiplierRecordedControl.MDUMultiplierRecordedControl.slot_live choices cycle states tokens stores previous inputs owner dut History Owner.
 have[CapturedFU _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)previous inputs states middle_inputs middle_states dut middle Consume.
 have Width:size(Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut))= 3 by rewrite DUTIssueControlContract.DUTIssueControlContract.observed_fu NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Fit:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut))=Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)by exact(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _ Width).
 rewrite Fit in CapturedFU.
 have FU:Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 3 2 by rewrite -CapturedFU WBFU.
 have[FlushEq FlushWidth]:=MscratchPhaseControl.MscratchPhaseControl.csr_flush_equal_and_width dut.
 have Zero:is_zero(Store.acc 7951%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut))=true by rewrite FlushEq Flush.
 have[flush FlushWord]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ FlushWidth.
 have Clear:Store.acc 7951%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=[::false].
 { destruct flush;last exact FlushWord. by rewrite FlushWord in Zero. }
 have Request:=MDURequestControl.MDURequestControl.fu2_input_valid dut true false FU Live Clear.
 by rewrite Request.
Qed.
End Views.
Print Assumptions actual_request.
End MInstructionActualRequest.
