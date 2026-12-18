From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection ValueFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CSRRegister MemoryQueueOccupancyCone MemoryQueueOccupancyStep.
Module MemoryQueueBoolean.
Module C := LoCircuit.LoCircuit.
Module S := MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.
Module O := MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.
Import ActualFlatEdgeView ActualRegisterLane.
Lemma fit_bit word : exists b, C.fit (Fuint 1) word = [::b].
Proof.
 destruct word as [|b tail].
 - exists false. reflexivity.
 - exists b. unfold C.fit, zext. simpl. rewrite ?take0. reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Theorem next_boolean {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) read :
 exists b, Store.acc (O.full read) (C.next_registers (view_state view)) = [::b].
Proof.
 have [_ [_ [_ [_ [Member [Before [After Tail]]]]]]] := S.binding read.
 have [word [Value Saved]] := lane_driver_value view (O.full read) 1 (S.clock read)
  (take (S.declaration read) lo_module_0_stmts) (drop (S.declaration read).+1 lo_module_0_stmts)
  (take (S.drive read) lo_module_0_stmts) (drop (S.drive read).+1 lo_module_0_stmts)
  (S.body read) (S.declaration_split read) (S.drive_split read) Member Before After Tail.
 rewrite Saved. exact (fit_bit word).
Qed.
Print Assumptions next_boolean.
End MemoryQueueBoolean.
