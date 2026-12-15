From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require AUIPCEXPacketOperands AUIPCEXControlCases ReferenceAUIPCThreeViewFields.
Module AUIPCSelectedPacketOperands.



Theorem selected_normal_operands choices cycle older i0 s0 i1 s1 i2 s2 tokens stores
 (ex:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (wb:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 s1)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)s1 i2 s2)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle s0 tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc 33911%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)=from_nat 3 0 ->
 exists issue enqueue source,
 stores owner=Some issue /\enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 AUIPCInstructionClassDecode.AUIPCInstructionClassDecode.pattern(Store.acc 3388%num source) /\
 is_zero(Store.acc 50659%num source)=true /\
 Store.acc 8141%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 3387%num source) /\
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)=from_nat 7 64 /\
 Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)=CommitPCContract.CommitPCContract.pc_sign_extension39(Store.acc 8141%num issue) /\
 Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)).
Proof.
 move=>History Slot Active FU.
 have Pattern:=ReferenceAUIPCThreeViewFields.ReferenceAUIPCThreeViewFields.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ ex wb reference Active.
 exact(AUIPCEXPacketOperands.AUIPCEXPacketOperands.same_owner_operands choices cycle s0 tokens stores older i0 ex owner History Slot Pattern FU).
Qed.
End AUIPCSelectedPacketOperands.
