From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import QueueRingWrittenAlgebra DUTQueueHeadControl DUTQueueEnqueueControl DUTQueueReadyControl
 CSRPortPCQueueNodes CSRPortPCQueueRead.
Module CSRPortPCQueueWrite.
Import CheckerRows.CheckerRows CSRPortPCQueueNodes.CSRPortPCQueueNodes CSRPortPCQueueRead.CSRPortPCQueueRead.
Lemma p0:chain S.table S.base regs 1 1332%num 1331%num [::102315].
Proof. vm_compute;reflexivity. Qed.
Lemma p1:chain S.table S.base regs 1 1330%num 1329%num [::102316].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma amount (a b:bool):
 (if a && b then DUTQueueHeadControl.amount b false else 0)=(if a && b then 1 else 0).
Proof. by case:a;case:b. Qed.
Lemma counts (b:bool):
 [::0<DUTQueueEnqueueControl.amount b false]=[::b] /\
 [::1<DUTQueueEnqueueControl.amount b false]=[::false] /\ [::b]=[::b].
Proof. by case:b. Qed.
Section Source.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem update h t (v f:bool) :
 at_pointer s h t ->
 Store.acc 2223%num s=[::v] ->
 Store.acc 2221%num s=[::false] ->
 typed te s 1876%num 1 [::f] ->
 let push:=QueueRingWrittenAlgebra.allow h t && v in
 typed te s 313%num 2 (from_nat 2 (if f then 0 else Nat.modulo (h+(if push then 1 else 0)) 4)) /\
 Store.acc 3223%num s=from_nat 2 h /\ Store.acc 2225%num s=[::push] /\
 Store.acc 3002%num s=[::v] /\ Store.acc 2450%num s=[::false] /\ Store.acc 3334%num s=[::v].
Proof.
 move=> At A B Flush. have [H [T _]]:=At.
 have [Rear _]:=position snap _ _ At.
 have [_ [_ Space]]:=outputs snap _ _ At.
 pose allow:=QueueRingWrittenAlgebra.allow h t.
 have First:typed te s 2223%num 1 [::v]:=conj (single snap 2223%num ltac:(do 6 right;by left)) A.
 have Other:typed te s 2221%num 1 [::false]:=conj (single snap 2221%num ltac:(do 7 right;by left)) B.
 have Ready:ValueFlowCertificates.frontier_facts te s (DUTQueueReadyControl.frontier allow v false).
 { constructor;first exact First. constructor;first exact Other. constructor;first exact Space. constructor. }
 have [_ L]:=DUTQueueReadyControl.control_value _ _ _ _ _ allow v false 1331%num (Fuint 1) [::allow || ~~v]
   Ready (certReadyControl snap) (or_introl Logic.eq_refl).
 have [_ R0]:=DUTQueueReadyControl.control_value _ _ _ _ _ allow v false 1329%num (Fuint 1) [::allow || ~~false]
   Ready (certReadyControl snap) (or_intror (or_introl Logic.eq_refl)).
 have In:ValueFlowCertificates.frontier_facts te s (DUTQueueEnqueueControl.frontier allow v false).
 { constructor;first exact First. constructor;first exact Other.
   constructor;first exact (conj (single snap 1332%num ltac:(do 4 right;by left))
      (Logic.eq_trans (path_value snap _ _ _ _ p0) (f_equal (C.fit (Fuint 1)) L))).
   constructor;last constructor.
   exact (conj (single snap 1330%num ltac:(do 5 right;by left))
      (Logic.eq_trans (path_value snap _ _ _ _ p1) (f_equal (C.fit (Fuint 1)) R0))). }
 have Run:=fun i q b => DUTQueueEnqueueControl.control_value _ _ _ _ _ allow v false i q b In (certEnqueueControl snap).
 have [_ FirstVal]:=Run 3334%num (Fuint 1) [::v] (or_introl Logic.eq_refl).
 have [_ One]:=Run 3002%num (Fuint 1) [::0<DUTQueueEnqueueControl.amount v false] ltac:(do 2 right;by left).
 have [_ Two]:=Run 2450%num (Fuint 1) [::1<DUTQueueEnqueueControl.amount v false] ltac:(do 3 right;by left).
 have W:=Run 2225%num (Fuint 1) [::allow && (v || false)] ltac:(do 4 right;by left).
 rewrite orbF in W.
 have Tr:ValueFlowCertificates.frontier_facts te s (DUTQueueHeadControl.frontier h v false (allow && v) f).
 { constructor;first exact Rear. constructor;first exact First. constructor;first exact Other.
   constructor;first exact W. constructor;first exact Flush. constructor. }
 have [_ X]:=DUTQueueHeadControl.control_value _ _ _ _ _ h v false (allow && v) f 3223%num (Fuint 2)
   (from_nat 2 h) H Tr (certHeadControl snap) (or_introl Logic.eq_refl).
 have Result:=DUTQueueHeadControl.control_value _ _ _ _ _ h v false (allow && v) f 313%num (Fuint 2)
   (from_nat 2 (if f then 0 else Nat.modulo (h+(if allow && v then DUTQueueHeadControl.amount v false else 0)) 4))
   H Tr (certHeadControl snap) ltac:(do 2 right;by left).
 have Amount:(if allow && v then DUTQueueHeadControl.amount v false else 0)=(if allow && v then 1 else 0)
    := amount allow v.
 rewrite Amount in Result. split;first exact Result. split;first exact X.
 split;first exact (proj2 W).
 rewrite One Two FirstVal. exact (counts v).
Qed.
End Source.
Print Assumptions update.
End CSRPortPCQueueWrite.
