From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryRequestPipelineReturnStep DUTMemoryRequestPipelineFaultBlocksCapture.
Module DUTMemoryRequestPipelineNextFault.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma size_4301:size(Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
Proof.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4301%num (@Eref VarOrder.T (5278%num))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 46(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4301%num (@Eref VarOrder.T (5278%num)) Node(erefl true).
 rewrite -Typed(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4301 view)in Value.
 by rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma size_4299:size(Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
Proof.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4299%num (@Eref VarOrder.T (5247%num))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 73(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4299%num (@Eref VarOrder.T (5247%num)) Node(erefl true).
 rewrite -Typed(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4299 view)in Value.
 by rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Theorem next_fault_raw:
 (Store.acc 4302%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true] \/Store.acc 4300%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]) ->
 (Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] \/Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]).
Proof.
 move=> Fault.
 have NextLoad:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4301 view).
 have NextStore:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4299 view).
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in NextLoad,NextStore.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ size_4301)in NextLoad.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ size_4299)in NextStore.
 destruct Fault as[Load|Store].
 - left. case Reset:(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in NextLoad;rewrite NextLoad in Load;first exact Load. discriminate Load.
 - right. case Reset:(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in NextStore;rewrite NextStore in Store;first exact Store. discriminate Store.
Qed.
Theorem next_fault_blocks_snapshots:
 (Store.acc 4302%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true] \/Store.acc 4300%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]) ->
 Store.acc 3741%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\ Store.acc 3726%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof. move=> Fault. exact(DUTMemoryRequestPipelineFaultBlocksCapture.DUTMemoryRequestPipelineFaultBlocksCapture.fault_blocks_snapshots view(or_intror(next_fault_raw Fault))). Qed.
End Actual.
Print Assumptions next_fault_blocks_snapshots.
End DUTMemoryRequestPipelineNextFault.
