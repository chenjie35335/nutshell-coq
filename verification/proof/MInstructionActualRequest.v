From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUMultiplierRecordedControl ReferenceMInstructionFields WBUControlFields DUTIssueControlContract CSRResetBubbles MscratchPhaseControl EffectiveWriteIntent MDURequestControl.
Module MInstructionActualRequest.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module F:=ReferenceMInstructionFields.ReferenceMInstructionFields.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Section Views.
Context choices cycle previous inputs states middle_inputs middle_states reference_inputs reference_states
 (dut:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states).
Lemma actual_request tokens stores owner op:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 T.ex_token tokens=Some owner ->is_zero(Store.acc(F.guard op)(L.lane_store reference))=false ->
 Store.acc 7879%num(L.lane_store middle)=from_nat 3 2 ->is_zero(Store.acc 41551%num(L.lane_store dut))=false.
Proof.
 move=>History Owner Active WBFU.
 have[Valid _]:=F.active_instruction reference op Active.
 have Enc:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ dut middle reference.
 have Consume:is_zero(Store.acc 8256%num(L.lane_store dut))=false.
 { case E:(is_zero(Store.acc 8256%num(L.lane_store dut)));last reflexivity.
   rewrite Enc E /= !andbF in Valid. discriminate Valid. }
 have Flush:is_zero(Store.acc 8320%num(L.lane_store dut))=true.
 { case E:(is_zero(Store.acc 8320%num(L.lane_store dut)));first reflexivity.
   rewrite Enc E /= !andbF in Valid. discriminate Valid. }
 have Live:=MDUMultiplierRecordedControl.MDUMultiplierRecordedControl.slot_live choices cycle states tokens stores previous inputs owner dut History Owner.
 have[CapturedFU _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)previous inputs states middle_inputs middle_states dut middle Consume.
 have Width:size(Store.acc 7967%num(L.lane_store dut))= 3 by rewrite DUTIssueControlContract.DUTIssueControlContract.observed_fu P.fit_uint_low size_low.
 have Fit:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 7967%num(L.lane_store dut))=Store.acc 7967%num(L.lane_store dut)by exact(P.fit_at_width 3 _ Width).
 rewrite Fit in CapturedFU.
 have FU:Store.acc 7967%num(L.lane_store dut)=from_nat 3 2 by rewrite -CapturedFU WBFU.
 have[FlushEq FlushWidth]:=MscratchPhaseControl.MscratchPhaseControl.csr_flush_equal_and_width dut.
 have Zero:is_zero(Store.acc 7951%num(L.lane_store dut))=true by rewrite FlushEq Flush.
 have[flush FlushWord]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ FlushWidth.
 have Clear:Store.acc 7951%num(L.lane_store dut)=[::false].
 { destruct flush;last exact FlushWord. by rewrite FlushWord in Zero. }
 have Request:=MDURequestControl.MDURequestControl.fu2_input_valid dut true false FU Live Clear.
 by rewrite Request.
Qed.
End Views.
Print Assumptions actual_request.
End MInstructionActualRequest.
