From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryReportFlags DUTMemoryReportFlagsEdge DUTMemoryReportFlagsCarry DUTMemoryRequestReportCapture.
Module DUTMemoryReportFlagLiveStep.
Definition live (source:Store.t):Prop:=is_zero(Store.acc 13%num source)=false \/is_zero(Store.acc 11%num source)=false.
Theorem next_live {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)r w:
 Store.acc 13%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::r] ->
 Store.acc 11%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::w] ->
 is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 1808%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 ((~~is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) || ~~is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=true \/live(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 live(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
Proof.
 move=> Read Write Reset Response Live.
 have[Tr[Tw[Er[Ew Rest]]]]:=DUTMemoryReportFlags.DUTMemoryReportFlags.flag_and_report_nodes _ _ _ _ _ view r w Read Write.
 cbn zeta in Er,Ew.
 have Nr:=DUTMemoryReportFlagsEdge.DUTMemoryReportFlagsEdge.flag_next view DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag _ Tr Er.
 have Nw:=DUTMemoryReportFlagsEdge.DUTMemoryReportFlagsEdge.flag_next view DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag _ Tw Ew.
 cbn[DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.reg]in Nr,Nw.
 unfold live in Live|-*. rewrite Read Write in Live. rewrite Nr Nw Reset Response.
 destruct r,w;
 case:(is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Live|-*;
 case:(is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Live|-*;
 cbn in *;intuition congruence.
Qed.
Theorem request_next_live {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)r w:
 Store.acc 13%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::r] ->
 Store.acc 11%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::w] ->
 is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 1808%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 live(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
Proof.
 move=> Read Write Reset Response Request.
 apply(next_live view r w Read Write Reset Response). left.
 exact(DUTMemoryRequestReportCapture.DUTMemoryRequestReportCapture.request_has_capture view Request).
Qed.
Print Assumptions next_live.
Print Assumptions request_next_live.
End DUTMemoryReportFlagLiveStep.
