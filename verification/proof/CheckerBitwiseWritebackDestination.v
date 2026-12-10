From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CheckerBitwiseDestination CheckerPastALUWriteback EXDestinationHistory WBUControlFields.
Module CheckerBitwiseWritebackDestination.
Lemma wb_capture_active k store slots owner :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k store slots)=Some owner ->
 is_zero(Store.acc 8256%num store)=false.
Proof.
 unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token].
 destruct(is_zero(Store.acc 1297%num store)),(is_zero(Store.acc 8320%num store)),(is_zero(Store.acc 8256%num store));cbn;intro Slot;try discriminate Slot;reflexivity.
Qed.
Theorem same_owner_wb_destination choices k states tokens stores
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
 Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=(if is_zero(Store.acc 50659%num source_store)then extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))else zeros 5).
Proof.
 move=> Slot Ordinary Active.
 have [issue_store[enqueue[source_store[At[Earlier[Capture[Instruction[RD WEN]]]]]]]]:=CheckerBitwiseDestination.CheckerBitwiseDestination.same_owner_destination choices k states tokens stores History view owner f Slot Ordinary Active.
 have [cycle[older[i0[s0[i1[s1[slots[origin[ex_view[wb_view[Cycle[Past[EXSlot[Preserve[WBHistory[WBSlot Data]]]]]]]]]]]]]]]]:=CheckerPastALUWriteback.CheckerPastALUWriteback.checker_alu_writeback choices k states tokens stores History owner Slot.
 have PastAt:origin owner=Some issue_store by rewrite -Preserve.
 have EXRD:=EXDestinationHistory.EXDestinationHistory.same_issue_history_destination choices cycle s0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 rewrite PastAt in EXRD. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXRD.
 have CaptureActive:=wb_capture_active _ _ _ _ WBSlot.
 have [_[WBTarget _]]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)older i0 s0 i1 s1 ex_view wb_view CaptureActive.
 rewrite EXRD ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent RD CheckerBitwiseDestination.CheckerBitwiseDestination.fit_destination in WBTarget.
 exists issue_store,enqueue,source_store,cycle,older,i0,s0,i1,s1,slots,origin,ex_view,wb_view.
 exact(conj At(conj Earlier(conj Capture(conj Cycle(conj Past(conj PastAt(conj WBHistory(conj WBSlot WBTarget)))))))).
Qed.
Print Assumptions same_owner_wb_destination.
End CheckerBitwiseWritebackDestination.
