From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTMemoryZeroStoreOperandIssue EXFunctionFUHistory EXIssuePayloadHistory EXFunctionPacketOrigin.
Module DUTMemoryZeroStoreOperand.
Theorem same_history_zero_store_operand choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 older inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states)owner issue:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 stores owner=Some issue ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 8378%num issue) ->
 extract 24 20(Store.acc 8378%num issue)=zeros 5 ->
 Store.acc 7572%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=> Slot At FU Pattern Field.
 have SameFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices k states tokens stores History _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) owner Slot.
 rewrite At in SameFU. change(Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue))in SameFU.
 have[origins[_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have[older_issue[issue_inputs[issue_states[issue_origins[issue_view[PastIssue[Same Captured]]]]]]]:=Witness owner issue At.
 have IssueFU:Store.acc 8337%num issue=from_nat 3 1.
 { rewrite FU in SameFU. rewrite Same in SameFU |- *.
   rewrite(DUTQueueFUInput.DUTQueueFUInput.function_input issue_view)in SameFU |- *.
   rewrite ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in SameFU. symmetry. exact SameFU. }
 have Zero:=DUTMemoryZeroStoreOperandIssue.DUTMemoryZeroStoreOperandIssue.recorded_store_zero choices k states tokens stores History owner issue At IssueFU Pattern Field.
 have Payload:=EXIssuePayloadHistory.EXIssuePayloadHistory.same_issue_history_payload choices k states tokens stores History _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) 3(erefl true)owner Slot.
 rewrite At in Payload.
 change(Store.acc 7572%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8325%num issue))in Payload.
 rewrite Payload Zero. reflexivity.
Qed.
Print Assumptions same_history_zero_store_operand.
End DUTMemoryZeroStoreOperand.
