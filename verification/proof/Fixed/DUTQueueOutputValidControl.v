From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel QueueRingWrittenAlgebra.
Module DUTQueueOutputValidFirst.
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_101336;lo_module_0_stmt_101337;lo_module_0_stmt_101338].
Definition frontier head tail := [::(314%num,(Fuint 2,from_nat 2 head));(312%num,(Fuint 2,from_nat 2 tail))].
Definition targets head tail : seq (VarOrder.T*(fgtyp*bits)) := [::(1295%num,(Fuint 1,[::head != tail]));(1887%num,(Fuint 2,from_nat 2 (Nat.modulo (tail+1) 4)))].
Definition check head tail := all (fun target=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier head tail) nodes)) (targets head tail).
Lemma certificate : all (fun head=>all (check head) (iota 0 4)) (iota 0 4)=true.
Proof. vm_compute. reflexivity. Qed.
Theorem control_value choices phase path te store head tail identifier typ word :
 head < 4 -> tail < 4 ->
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (frontier head tail) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) nodes ->
 List.In (identifier,(typ,word)) (targets head tail) ->
 TE.vtyp identifier te=typ /\ Store.acc identifier store=word.
Proof.
 move=> Head Tail Frontier Equations Member.
 have H:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ certificate
 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.in_four head Head).
 have T:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ H
 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.in_four tail Tail).
 have Check:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ T Member.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound
 _ _ _ _ _ choices phase path te store Frontier Equations Check).
Qed.
Print Assumptions control_value.
End DUTQueueOutputValidFirst.
Module DUTQueueOutputValidSecond.
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_101559;lo_module_0_stmt_101560].
Definition frontier head tail := [::(314%num,(Fuint 2,from_nat 2 head));(1887%num,(Fuint 2,from_nat 2 (Nat.modulo (tail+1) 4)));(1296%num,(Fuint 1,[::head != tail]))].
Definition targets head tail : seq (VarOrder.T*(fgtyp*bits)) := [::(1183%num,(Fuint 1,[::(head != Nat.modulo (tail+1) 4) && (head != tail)]))].
Definition check head tail := all (fun target=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier head tail) nodes)) (targets head tail).
Lemma certificate : all (fun head=>all (check head) (iota 0 4)) (iota 0 4)=true.
Proof. vm_compute. reflexivity. Qed.
Theorem control_value choices phase path te store head tail identifier typ word :
 head < 4 -> tail < 4 ->
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (frontier head tail) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) nodes ->
 List.In (identifier,(typ,word)) (targets head tail) ->
 TE.vtyp identifier te=typ /\ Store.acc identifier store=word.
Proof.
 move=> Head Tail Frontier Equations Member.
 have H:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ certificate
 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.in_four head Head).
 have T:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ H
 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.in_four tail Tail).
 have Check:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ T Member.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound
 _ _ _ _ _ choices phase path te store Frontier Equations Check).
Qed.
Print Assumptions control_value.
End DUTQueueOutputValidSecond.
