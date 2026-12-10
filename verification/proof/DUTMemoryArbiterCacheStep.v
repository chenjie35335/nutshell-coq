From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMemoryArbiterHandshake DUTMemoryArbiterSourceTransition DUTMemoryArbiterFrame.
Module DUTMemoryArbiterCacheStep.
Lemma cache_fire_boolean {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 3517%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[:: ~~is_zero(Store.acc 3517%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3517%num (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 213%num)(@Eref VarOrder.T 58%num))ltac:(apply DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.control_equation_pending;cbn[DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.control_equation_statements List.In];tauto).
 have [_ Value]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 3517%num 213%num 58%num(DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.type_213 view)(DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.type_58 view)Node.
 by rewrite Value not_is_zero_singleton.
Qed.
Theorem next_source_cache_fire {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 7196%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 271%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then
 LoCircuit.LoCircuit.fit(Fuint 2)(if is_zero(Store.acc 3517%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 7196%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 7258%num(ActualRegisterLane.ActualRegisterLane.lane_store view))else[::false;false].
Proof.
 have [Equal Idle]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.actual_handshake view.
 rewrite(DUTMemoryArbiterSourceTransition.DUTMemoryArbiterSourceTransition.next_source view)/DUTMemoryArbiterSourceTransition.DUTMemoryArbiterSourceTransition.source_value -Equal.
 case Fire:(is_zero(Store.acc 3517%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by destruct(is_zero(Store.acc 7245%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - have True:Store.acc 3517%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] by rewrite(cache_fire_boolean view)Fire.
   by rewrite(Idle True).
Qed.
Print Assumptions next_source_cache_fire.
End DUTMemoryArbiterCacheStep.
