From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CheckerBitwiseControlPacket CheckerBitwiseWritebackDestination ALURawWriteIntent EXWriteEnableHistory EXTokenHistoryValidity EffectiveWriteIntent EffectiveWriteIntentBindings.
From NutProof Require ReferenceBitwiseDestination RFPendingEffect CheckerBitwiseWritebackControl.
Module CheckerBitwiseWritebackReferenceTarget.
Theorem same_owner_reference_target choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner f :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists issue_store enqueue source_store cycle older i0 s0 i1 s1 slots origin
 (ex_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (wb_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 s1),
 stores owner=Some issue_store /\ enqueue<owner /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 k=cycle.+2 /\ EXFunctionHistory.EXFunctionHistory.origin_history choices cycle s0 slots origin /\ origin owner=Some issue_store /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+1 s1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)slots)(EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)origin) /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)slots)=Some owner /\
 Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=(if is_zero(Store.acc 50659%num source_store)then Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else zeros 5) /\
 Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=[::is_zero(Store.acc 50659%num source_store)] /\
 RFPendingEffect.RFPendingEffect.physical_contract (RFPendingEffect.RFPendingEffect.actual_effect wb_view cycle.+1 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle (ActualRegisterLane.ActualRegisterLane.lane_store ex_view) slots)).
Proof.
 move=> Slot Ordinary Active.
 have [issue_store[enqueue[source_store[cycle[older[i0[s0[i1[s1[slots[origin[ex_view[wb_view[At[Earlier[Capture[Cycle[Past[PastAt[WBHistory[WBSlot[RD WEN]]]]]]]]]]]]]]]]]]]]]]:=CheckerBitwiseWritebackControl.CheckerBitwiseWritebackControl.same_owner_wb_control choices k states tokens stores History view owner f Slot Ordinary Active.
 have ReferenceRD:=ReferenceBitwiseDestination.ReferenceBitwiseDestination.actual_field view f Ordinary Active.
 rewrite -ReferenceRD in RD.
 exists issue_store,enqueue,source_store,cycle,older,i0,s0,i1,s1,slots,origin,ex_view,wb_view.
 have Contract:= (RFPendingEffect.RFPendingEffect.actual_effect_contract wb_view cycle.+1 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle (ActualRegisterLane.ActualRegisterLane.lane_store ex_view) slots)).
 exact(conj At(conj Earlier(conj Capture(conj Cycle(conj Past(conj PastAt(conj WBHistory(conj WBSlot(conj RD(conj WEN Contract)))))))))).
Qed.
Print Assumptions same_owner_reference_target.
End CheckerBitwiseWritebackReferenceTarget.
