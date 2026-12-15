From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require AUIPCEXControlCases ReferenceAUIPCThreeViewFields ReferenceAUIPCInstructionFields CSRResetBubbles WBUControlFields.
Module AUIPCThreeViewFunctionFromWB.



Theorem actual_function choices k states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->is_zero(Store.acc 33911%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)=from_nat 3 0 ->Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7 64.
Proof.
 move=>History Slot Active WBFU.
 have Pattern:=ReferenceAUIPCThreeViewFields.ReferenceAUIPCThreeViewFields.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Active.
 have[issue[enqueue[source[At[Earlier[Capture[RawPattern[FU[Function Fault]]]]]]]]]:=AUIPCEXControlCases.AUIPCEXControlCases.same_owner_controls choices k states tokens stores previous inputs dut owner History Slot Pattern.
 have[Valid _]:=ReferenceAUIPCInstructionFields.ReferenceAUIPCInstructionFields.active_instruction reference Active.
 have Enc:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ dut middle reference.
 have Consume:is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=false.
 { case E:(is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)));last reflexivity.
   rewrite Enc E /= !andbF in Valid. discriminate Valid. }
 have[Captured _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous inputs states middle_inputs middle_states dut middle Consume.
 rewrite FU in Captured.
 case Clear:(is_zero(Store.acc 50659%num source))in Captured,Function;first exact Function.
 rewrite WBFU in Captured. discriminate Captured.
Qed.
End AUIPCThreeViewFunctionFromWB.
