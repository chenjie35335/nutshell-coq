From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require EXFunctionIssueWitness EXIssuePayloadHistory DUTQueueHistorySelectedOperands DUTIssueSelectedOperands CSROperand2Address ParameterizedRFTransitionCone.
Module CSRSelectedImmediateHistory.







Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem same_owner_immediate choices k states tokens stores previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner issue:
 NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->stores owner=Some issue ->
 Store.acc 8102%num issue=[::true] ->
 Store.acc 43683%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 12(Store.acc 8088%num issue).
Proof.
 move=>History Slot At Kind.
 have Payload:=EXIssuePayloadHistory.EXIssuePayloadHistory.same_issue_history_payload choices k states tokens stores History(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Right:=Payload 3(Logic.eq_refl true)owner Slot.
 rewrite At in Right. cbn[EXIssuePayloadHistory.EXIssuePayloadHistory.sink EXIssuePayloadHistory.EXIssuePayloadHistory.source EXIssuePayloadHistory.EXIssuePayloadHistory.width NutProof.EXFunctionHistory.EXFunctionHistory.field_value]in Right.
 have[origins[_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have Event:=Witness owner issue At.
 destruct Event as[older[issue_inputs[past[pastorigins[issue_view[Past[Same Capture]]]]]]]. subst issue.
 have[ex1[wb1[ex2[wb2[Bits[Left Selected]]]]]]:=DUTQueueHistorySelectedOperands.DUTQueueHistorySelectedOperands.history_issue_selected_operands choices owner older issue_inputs past pastorigins issue_view Past Capture.
 rewrite(CSROperand2Address.CSROperand2Address.actual_address view)Right Selected.
 rewrite /DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand Kind.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (Logic.eq_refl true:12<=64)). reflexivity.
Qed.
End CSRSelectedImmediateHistory.
Print Assumptions CSRSelectedImmediateHistory.same_owner_immediate.
