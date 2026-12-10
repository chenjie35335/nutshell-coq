From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CheckerBitwiseWritebackReferenceTarget.
Module CheckerBitwisePhysicalEffect.
Lemma controls p : List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset p=8144%num /\
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_enable p=8029%num /\
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p=8027%num /\
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_data p=8025%num.
Proof.
 intro InLanes. unfold DUTRFSharedMetadata.DUTRFSharedMetadata.lanes in InLanes. apply List.in_map_iff in InLanes as [iw[Same Member]].
 subst p. destruct iw. repeat split;reflexivity.
Qed.
Theorem same_owner_physical_effect choices k states tokens stores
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
 forall p,List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 Store.acc (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state wb_view))=
 if is_zero(Store.acc 8144%num (ActualRegisterLane.ActualRegisterLane.lane_store wb_view))then
 if is_zero(Store.acc 50659%num source_store)then
 if Store.acc 15936%num (ActualRegisterLane.ActualRegisterLane.lane_store view)==from_nat 5(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p)then
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store wb_view))else
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(ActualRegisterLane.ActualRegisterLane.lane_store wb_view))else
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(ActualRegisterLane.ActualRegisterLane.lane_store wb_view))else from_nat 64 0.
Proof.
 move=> Slot Ordinary Active.
 have [issue_store[enqueue[source_store[cycle[older[i0[s0[i1[s1[slots[origin[ex_view[wb_view[At[Earlier[Capture[Cycle[Past[PastAt[WBHistory[WBSlot[RD[WEN Contract]]]]]]]]]]]]]]]]]]]]]]]:=CheckerBitwiseWritebackReferenceTarget.CheckerBitwiseWritebackReferenceTarget.same_owner_reference_target choices k states tokens stores History view owner f Slot Ordinary Active.
 exists issue_store,enqueue,source_store,cycle,older,i0,s0,i1,s1,slots,origin,ex_view,wb_view.
 apply(conj At). apply(conj Earlier). apply(conj Capture). apply(conj Cycle). apply(conj Past). apply(conj PastAt). apply(conj WBHistory). apply(conj WBSlot). apply(conj RD). apply(conj WEN).
 move=>p Member.
 have Next:=Contract p Member.
 have [Reset[Enable[Destination Data]]]:=controls p Member.
 unfold RFPendingEffect.RFPendingEffect.next_value in Next.
 cbn[RFPendingEffect.RFPendingEffect.actual_effect RFPendingEffect.RFPendingEffect.effect_next_registers RFPendingEffect.RFPendingEffect.effect_state]in Next.
 rewrite Reset Enable Destination Data RD WEN in Next.
 case Clear:(is_zero(Store.acc 50659%num source_store))in Next|-*;exact Next.
Qed.
Print Assumptions same_owner_physical_effect.
End CheckerBitwisePhysicalEffect.
