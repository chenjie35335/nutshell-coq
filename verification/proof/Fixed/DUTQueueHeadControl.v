From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel QueueRingControlAlgebra.
Module DUTQueueHeadControl.
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_99832;lo_module_0_stmt_99833;lo_module_0_stmt_99834;lo_module_0_stmt_99835;lo_module_0_stmt_99836;lo_module_0_stmt_99840;lo_module_0_stmt_99841;lo_module_0_stmt_100392;lo_module_0_stmt_100393;lo_module_0_stmt_100889;lo_module_0_stmt_100890;lo_module_0_stmt_101111;lo_module_0_stmt_101568].
Definition amount (v0 v1:bool) := (if v0 then 1 else 0)+(if v1 then 1 else 0).
Definition frontier head (v0 v1 wen flush:bool) := [::
 (314%num,(Fuint 2,from_nat 2 head));
 (2223%num,(Fuint 1,[::v0]));(2221%num,(Fuint 1,[::v1]));
 (2225%num,(Fuint 1,[::wen]));(1876%num,(Fuint 1,[::flush]))].
Definition targets head v0 v1 wen (flush:bool) : seq (VarOrder.T*(fgtyp*bits)) := [::
 (3223%num,(Fuint 2,from_nat 2 head));
 (2890%num,(Fuint 2,from_nat 2 (Nat.modulo (head+1) 4)));
 (313%num,(Fuint 2,from_nat 2 (if flush then 0 else Nat.modulo (head+(if wen then amount v0 v1 else 0)) 4)))].
Definition check head v0 v1 wen flush :=
 all (fun target=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier head v0 v1 wen flush) nodes))
 (targets head v0 v1 wen flush).
Lemma certificate : all (fun head=>all (fun v0=>all (fun v1=>all (fun wen=>all (check head v0 v1 wen)
 [::false;true]) [::false;true]) [::false;true]) [::false;true]) (iota 0 4)=true.
Proof. vm_compute. reflexivity. Qed.
Theorem control_value choices phase path te store head v0 v1 wen flush identifier typ word :
 head < 4 ->
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (frontier head v0 v1 wen flush) ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) nodes ->
 List.In (identifier,(typ,word)) (targets head v0 v1 wen flush) ->
 TE.vtyp identifier te=typ /\ Store.acc identifier store=word.
Proof.
 move=> Head Frontier Equations Member.
 have H:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ certificate
 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.in_four head Head).
 have V0:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ H
 (QueueRingControlAlgebra.QueueRingControlAlgebra.bool_member v0).
 have V1:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ V0
 (QueueRingControlAlgebra.QueueRingControlAlgebra.bool_member v1).
 have W:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ V1
 (QueueRingControlAlgebra.QueueRingControlAlgebra.bool_member wen).
 have F:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ W
 (QueueRingControlAlgebra.QueueRingControlAlgebra.bool_member flush).
 have Check:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ F Member.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound
 _ _ _ _ _ choices phase path te store Frontier Equations Check).
Qed.
Print Assumptions control_value.
End DUTQueueHeadControl.
