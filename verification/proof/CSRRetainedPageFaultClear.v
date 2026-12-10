From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTLSUPFRoute DUTPageFaultSources DUTMemoryRequestPipelineReturnStep DUTMemoryRequestPipelineRegistersCarry DUTMemoryRequestPipelineSuccessfulNextFault DUTMemoryProductiveWalkerStep.
Module CSRRetainedPageFaultClear.
Section Current.
Context{choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem retained_clear:
 Store.acc 4302%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 4300%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 1055%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 1053%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Load Store. split.
 - by rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_1055 view)(DUTLSUPFRoute.DUTLSUPFRoute.alias_3643 view)Load.
 - by rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_1053 view)(DUTLSUPFRoute.DUTLSUPFRoute.alias_3642 view)Store.
Qed.
Theorem combined_clear:
 Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 1055%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 1053%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Clear.
 have Alias:=DUTLSUPFRoute.DUTLSUPFRoute.page_fault_alias view.
 rewrite Clear in Alias.
 have[load[store[Load[Store[Combined Rest]]]]]:=DUTPageFaultSources.DUTPageFaultSources.shared_sources view.
 rewrite Alias in Combined.
 destruct load,store;try discriminate Combined;exact(conj Load Store).
Qed.
End Current.
Theorem next_clear_current choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 4302%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state before))=[::false] ->
 Store.acc 4300%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state before))=[::false] ->
 Store.acc 1055%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false] /\
 Store.acc 1053%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
Proof.
 move=>Load Store. apply(retained_clear after).
 - by rewrite(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices p0 p1 older i0 s0 i1 s1 before after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault).
 - by rewrite(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices p0 p1 older i0 s0 i1 s1 before after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault).
Qed.
Theorem reset_current choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 Store.acc 1055%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false] /\
 Store.acc 1053%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
Proof.
 move=>Reset.
 have Load:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value before DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4301 before).
 have Store:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value before DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4299 before).
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in Load,Store.
 rewrite Reset in Load,Store.
 exact(next_clear_current choices p0 p1 older i0 s0 i1 s1 before after Load Store).
Qed.
Theorem successful_return_current choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=false ->
 Store.acc 1055%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false] /\
 Store.acc 1053%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
Proof.
 move=>Capture.
 have[Load Store]:=DUTMemoryRequestPipelineSuccessfulNextFault.DUTMemoryRequestPipelineSuccessfulNextFault.successful_capture_next_clear choices p0 p1 older i0 s0 i1 s1 before middle Capture.
 exact(next_clear_current choices p1 p2 s0 i1 s1 i2 s2 middle after Load Store).
Qed.
Theorem idle_empty_current choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)=from_nat 3 0 ->
 is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->
 Store.acc 1055%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false] /\
 Store.acc 1053%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
Proof.
 move=>Idle Empty.
 have[_[Load Store]]:=DUTMemoryProductiveWalkerStep.DUTMemoryProductiveWalkerStep.idle_empty_next choices p0 p1 older i0 s0 i1 s1 before middle Idle Empty.
 exact(next_clear_current choices p1 p2 s0 i1 s1 i2 s2 middle after Load Store).
Qed.
Print Assumptions combined_clear.
Print Assumptions reset_current.
Print Assumptions successful_return_current.
Print Assumptions idle_empty_current.
End CSRRetainedPageFaultClear.
