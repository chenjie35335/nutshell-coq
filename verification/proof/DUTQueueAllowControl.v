From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets QueueRingWrittenAlgebra.
Module DUTQueueAllowControl.
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_62049;lo_module_0_stmt_62050;lo_module_0_stmt_62051;lo_module_0_stmt_62052;lo_module_0_stmt_62053;lo_module_0_stmt_62054;lo_module_0_stmt_62055;lo_module_0_stmt_62056].
Definition frontier head tail := [::(314%num,(Fuint 2,from_nat 2 head));(312%num,(Fuint 2,from_nat 2 tail))].
Definition check head tail := ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target
 (2220%num) (Fuint 1) [::QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow head tail]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier head tail) nodes).
Lemma certificate : all (fun head=>all (check head) (iota 0 4)) (iota 0 4)=true.
Proof. vm_compute. reflexivity. Qed.
Theorem allow_value choices phase path te store head tail :
 head < 4 -> tail < 4 ->
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (frontier head tail) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) nodes ->
 Store.acc (2220%num) store=[::QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow head tail].
Proof.
 move=> Head Tail Frontier Equations.
 have H:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ certificate
 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.in_four head Head).
 have T:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ H
 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.in_four tail Tail).
 exact (proj2 (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound
 _ _ _ _ _ choices phase path te store Frontier Equations T)).
Qed.
Print Assumptions allow_value.
End DUTQueueAllowControl.
