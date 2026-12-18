From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection ValueFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CSRRegister MemoryQueueOccupancyCone MemoryQueueOccupancyStep MemoryQueueOrigin MemoryQueueControlBits MemoryQueueActualEvent.
Module MemoryQueueActualTransition.
Export SharedCircuitAliases.ExportCircuit.
Module H := MemoryQueueOrigin.MemoryQueueOrigin.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Import ActualFlatEdgeView ActualRegisterLane.
Definition event {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) read :=
 H.Event (negb (is_zero (Store.acc (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.reset read) (lane_store view))))
 (negb (is_zero (Store.acc (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.push read) (lane_store view))))
 (negb (is_zero (Store.acc (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.pop read) (lane_store view)))).
Theorem next_exact {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) read filled :
 Store.acc (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.full read) (lane_store view) = [::filled] ->
 Store.acc (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.full read) (C.next_registers (view_state view)) =
 [::H.next filled (event view read)].
Proof.
 move=> Full.
 have [pushed [popped Front]] := MemoryQueueControlBits.MemoryQueueControlBits.frontier view read filled Full.
 have Tail := List.Forall_inv_tail Front.
 have [_ Push] := List.Forall_inv Tail.
 have [_ Pop] := List.Forall_inv (List.Forall_inv_tail Tail).
 have Next := MemoryQueueActualEvent.MemoryQueueActualEvent.transition view read filled pushed popped Front.
 unfold event. cbn in Push,Pop. rewrite Push Pop.
 destruct pushed,popped; exact Next.
Qed.
Print Assumptions next_exact.
End MemoryQueueActualTransition.
