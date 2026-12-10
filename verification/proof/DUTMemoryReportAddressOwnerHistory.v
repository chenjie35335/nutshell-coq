From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require DUTMemoryReportAddressOwnerStep DUTMemoryReportPayloadEdge EXMemoryReportJointHistory.
Module DUTMemoryReportAddressOwnerHistory.
Theorem history_address choices k states tokens stores entry:
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k states tokens stores entry ->
 forall state,LoCircuit.LoCircuit.state_at[::]states=Some state ->
 DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.correspondence(Store.acc 9%num(LoCircuit.LoCircuit.current_values state))entry.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry before after History IH Evaluate].
 - move=> state Root e Same. discriminate Same.
 - move=> state Root.
   have Same:state=ActualFlatEdgeView.ActualFlatEdgeView.view_state after.
   { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root after. rewrite Root in Other. exact(Some_inj Other). }
   subst state.
   have Old:=IH(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.ActualFlatEdgeView.view_root before).
   have Next:=DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.next_owner_address before k tokens entry Old.
   have Carry:=DUTMemoryReportPayloadEdge.DUTMemoryReportPayloadEdge.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after DUTMemoryReportBindings.DUTMemoryReportBindings.Address.
   change(Store.acc 9%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=Store.acc 9%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)))in Carry.
   rewrite Carry. exact Next.
Qed.
Theorem current_address choices k states tokens stores entry phase previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)e:
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k states tokens stores entry ->entry=Some e ->
 Store.acc 9%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address e.
Proof.
 move=> History Entry.
 exact(history_address choices k states tokens stores entry History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)e Entry).
Qed.
Theorem current_address_width choices k states tokens stores entry phase previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)e:
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k states tokens stores entry ->entry=Some e ->
 size(Store.acc 9%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 39.
Proof.
 move=>History Entry. rewrite(current_address choices k states tokens stores entry phase previous inputs view e History Entry).
 unfold DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address.
 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Print Assumptions history_address.
Print Assumptions current_address.
End DUTMemoryReportAddressOwnerHistory.
