From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require MemoryQueueResetRoute.
Module MemoryQueueResetReference.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem normal_reference_reset q:
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have Raw:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1297%num 2%num 1
 ltac:(apply ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_pending;cbn[ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_statements List.In];tauto)
 (ActualReferenceReset.ActualReferenceReset.type_1297 view).
 change(is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.reset_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 by rewrite(MemoryQueueResetRoute.MemoryQueueResetRoute.queue_reset_raw_fit view q)Raw.
Qed.
End Actual.
Print Assumptions normal_reference_reset.
End MemoryQueueResetReference.
