From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel QueueRingControlAlgebra.
Module DUTQueueDequeueControl.
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_101561;lo_module_0_stmt_101562;lo_module_0_stmt_101563;lo_module_0_stmt_101564;lo_module_0_stmt_101565;lo_module_0_stmt_101566;lo_module_0_stmt_101567;lo_module_0_stmt_101569].
Definition frontier head tail (r0 r1 flush:bool) := [::
 (314%num,(Fuint 2,from_nat 2 head));(312%num,(Fuint 2,from_nat 2 tail));
 (1885%num,(Fuint 1,[::r0]));(1884%num,(Fuint 1,[::r1]));
 (1296%num,(Fuint 1,[::head != tail]));
 (1184%num,(Fuint 1,[::(head != Nat.modulo (tail+1) 4) && (head != tail)]));
 (1876%num,(Fuint 1,[::flush]))].
Definition targets head tail r0 r1 (flush:bool) : seq (VarOrder.T*(fgtyp*bits)) :=
 let amount:=QueueRingControlAlgebra.QueueRingControlAlgebra.dequeue head tail r0 r1 in [::
 (1881%num,(Fuint 2,from_nat 2 amount));
 (311%num,(Fuint 2,from_nat 2 (if flush then 0 else Nat.modulo (tail+amount) 4)))].
Definition check head tail r0 r1 flush :=
 all (fun target=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier head tail r0 r1 flush) nodes))
 (targets head tail r0 r1 flush).
Lemma certificate : all (fun head=>all (fun tail=>all (fun r0=>all (fun r1=>all (check head tail r0 r1)
 [::false;true]) [::false;true]) [::false;true]) (iota 0 4)) (iota 0 4)=true.
Proof. vm_compute. reflexivity. Qed.
Theorem control_value choices phase path te store head tail r0 r1 flush identifier typ word :
 head < 4 -> tail < 4 ->
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (frontier head tail r0 r1 flush) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) nodes ->
 List.In (identifier,(typ,word)) (targets head tail r0 r1 flush) ->
 TE.vtyp identifier te=typ /\ Store.acc identifier store=word.
Proof.
 move=> Head Tail Frontier Equations Member.
 have H:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ certificate
 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.in_four head Head).
 have T:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ H
 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.in_four tail Tail).
 have R0:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ T
 (QueueRingControlAlgebra.QueueRingControlAlgebra.bool_member r0).
 have R1:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ R0
 (QueueRingControlAlgebra.QueueRingControlAlgebra.bool_member r1).
 have F:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ R1
 (QueueRingControlAlgebra.QueueRingControlAlgebra.bool_member flush).
 have Check:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ F Member.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound
 _ _ _ _ _ choices phase path te store Frontier Equations Check).
Qed.
Print Assumptions control_value.
End DUTQueueDequeueControl.
