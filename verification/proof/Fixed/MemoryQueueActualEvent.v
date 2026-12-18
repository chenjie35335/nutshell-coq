From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection ValueFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CSRRegister MemoryQueueOccupancyCone MemoryQueueOccupancyStep MemoryQueueOrigin.
Module MemoryQueueActualEvent.
Export SharedCircuitAliases.ExportCircuit.
Module S := MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.
Module O := MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.
Module H := MemoryQueueOrigin.MemoryQueueOrigin.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Import ActualFlatEdgeView ActualRegisterLane.
Definition event {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) read pushed popped :=
 H.Event (negb (is_zero (Store.acc (S.reset read) (lane_store view)))) pushed popped.
Theorem transition {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) read filled pushed popped :
 V.frontier_facts (view_types view) (lane_store view) (O.frontier read filled pushed popped) ->
 Store.acc (O.full read) (C.next_registers (view_state view)) =
 [::H.next filled (event view read pushed popped)].
Proof.
 move=> Frontier. rewrite (S.next_value view read filled pushed popped Frontier).
 unfold H.next, event; simpl.
 destruct (is_zero (Store.acc (S.reset read) (lane_store view))), filled, pushed, popped; reflexivity.
Qed.
Print Assumptions transition.
End MemoryQueueActualEvent.
