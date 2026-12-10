From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require DUTMemoryReportDataOwnerStep DUTMemoryReportPayloadEdge EXMemoryReportJointHistory.
Module DUTMemoryReportDataOwnerHistory.
Theorem history_data choices k states tokens stores entry:
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k states tokens stores entry ->
 forall state,LoCircuit.LoCircuit.state_at[::]states=Some state ->
 DUTMemoryReportDataOwnerStep.DUTMemoryReportDataOwnerStep.correspondence(Store.acc 7%num(LoCircuit.LoCircuit.current_values state))entry.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry before after History IH Evaluate].
 - move=> state Root e Same Kind. discriminate Same.
 - move=> state Root.
   have Same:state=ActualFlatEdgeView.ActualFlatEdgeView.view_state after.
   { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root after. rewrite Root in Other. exact(Some_inj Other). }
   subst state.
   have Old:=IH(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.ActualFlatEdgeView.view_root before).
   have Next:=DUTMemoryReportDataOwnerStep.DUTMemoryReportDataOwnerStep.next_owner_data before k tokens entry Old.
   have Carry:=DUTMemoryReportPayloadEdge.DUTMemoryReportPayloadEdge.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after DUTMemoryReportBindings.DUTMemoryReportBindings.Data.
   change(Store.acc 7%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=Store.acc 7%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)))in Carry.
   rewrite Carry. exact Next.
Qed.
Theorem current_write_data choices k states tokens stores entry phase previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)e:
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k states tokens stores entry ->entry=Some e ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e=true ->
 Store.acc 7%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTMemoryReportDataOwnerStep.DUTMemoryReportDataOwnerStep.captured_data e.
Proof.
 move=> History Entry Kind.
 exact(history_data choices k states tokens stores entry History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)e Entry Kind).
Qed.
Print Assumptions history_data.
Print Assumptions current_write_data.
End DUTMemoryReportDataOwnerHistory.
