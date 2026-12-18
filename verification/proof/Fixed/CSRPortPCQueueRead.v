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
From NutFixed Require Import QueueRingWrittenAlgebra QueueRingControlAlgebra
 DUTQueueOutputValidControl DUTQueueDequeueControl DUTQueueAllowControl CSRPortPCQueueNodes.
Module CSRPortPCQueueRead.
Import CheckerRows.CheckerRows CSRPortPCQueueNodes.CSRPortPCQueueNodes.
Lemma ws:all (fun i=>check_wire S.table S.base i 1)
 [::1296%num;1184%num;1885%num;1884%num;1332%num;1330%num;2223%num;2221%num].
Proof. vm_compute;reflexivity. Qed.
Lemma wp:all (fun i=>check_wire S.table S.base i 2) [::314%num;312%num].
Proof. vm_compute;reflexivity. Qed.
Lemma p0:chain S.table S.base regs 1 1296%num 1295%num [::102335].
Proof. vm_compute;reflexivity. Qed.
Lemma p1:chain S.table S.base regs 1 1184%num 1183%num [::102391].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition typed (te:TE.env) (s:Store.t) i w word := TE.vtyp i te=Fuint w /\ Store.acc i s=word.
Definition at_pointer s h t := h<4 /\ t<4 /\ Store.acc 314%num s=from_nat 2 h /\ Store.acc 312%num s=from_nat 2 t.
Section Source.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma single i:
 List.In i [::1296%num;1184%num;1885%num;1884%num;1332%num;1330%num;2223%num;2221%num] ->
 TE.vtyp i te=Fuint 1.
Proof.
 move=> M. exact (wire snap _ _ (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ws M)).
Qed.
Lemma position h t:
 at_pointer s h t ->
 typed te s 314%num 2 (from_nat 2 h) /\ typed te s 312%num 2 (from_nat 2 t).
Proof.
 move=> [_ [_ [H T]]]. have /andP[A /andP[B _]]:=wp.
 exact (conj (conj (wire snap _ _ A) H) (conj (wire snap _ _ B) T)).
Qed.
Theorem outputs h t:at_pointer s h t ->
 typed te s 1296%num 1 [::h != t] /\
 typed te s 1184%num 1 [::(h != Nat.modulo (t+1) 4) && (h != t)] /\
 typed te s 2220%num 1 [::QueueRingWrittenAlgebra.allow h t].
Proof.
 move=> At. have [Rear Front]:=position _ _ At. have [H [T _]]:=At.
 have B:ValueFlowCertificates.frontier_facts te s (DUTQueueOutputValidFirst.frontier h t).
 { constructor;first exact Rear. constructor;first exact Front. constructor. }
 have [_ V0]:=DUTQueueOutputValidFirst.control_value _ _ _ _ _ h t 1295%num (Fuint 1) [::h != t]
  H T B (certOutputValidFirst snap) (or_introl Logic.eq_refl).
 have X:=DUTQueueOutputValidFirst.control_value _ _ _ _ _ h t 1887%num (Fuint 2) (from_nat 2 (Nat.modulo (t+1) 4))
  H T B (certOutputValidFirst snap) (or_intror (or_introl Logic.eq_refl)).
 have V:typed te s 1296%num 1 [::h != t].
 { split;first exact (single _ (or_introl Logic.eq_refl)). by rewrite (path_value snap _ _ _ _ p0) V0. }
 have Y:ValueFlowCertificates.frontier_facts te s (DUTQueueOutputValidSecond.frontier h t).
 { constructor;first exact Rear. constructor;first exact X. constructor;first exact V. constructor. }
 have [_ V1]:=DUTQueueOutputValidSecond.control_value _ _ _ _ _ h t 1183%num (Fuint 1)
    [::(h != Nat.modulo (t+1) 4) && (h != t)] H T Y (certOutputValidSecond snap) (or_introl Logic.eq_refl).
 split;first exact V. split.
 - split;first exact (single _ (or_intror (or_introl Logic.eq_refl))).
   by rewrite (path_value snap _ _ _ _ p1) V1.
 exact (DUTQueueAllowControl.control_value _ _ _ _ _ h t 2220%num (Fuint 1) [::QueueRingWrittenAlgebra.allow h t]
 H T B (certAllowControl snap) (or_introl Logic.eq_refl)).
Qed.
Theorem update h t r f :
 at_pointer s h t ->
 Store.acc 1885%num s=[::r] ->
 Store.acc 1884%num s=[::false] ->
 typed te s 1876%num 1 [::f] ->
 typed te s 311%num 2 (from_nat 2 (if f then 0 else Nat.modulo (t+QueueRingControlAlgebra.dequeue h t r false) 4)).
Proof.
 move=> At R Z Flush.
 have [H [T _]]:=At. have [Rear Front]:=position _ _ At. have [A [B _]]:=outputs _ _ At.
 have W:ValueFlowCertificates.frontier_facts te s (DUTQueueDequeueControl.frontier h t r false f).
 { constructor;first exact Rear. constructor;first exact Front.
   constructor;first exact (conj (single 1885%num ltac:(do 2 right;by left)) R).
   constructor;first exact (conj (single 1884%num ltac:(do 3 right;by left)) Z).
   constructor;first exact A. constructor;first exact B. constructor;first exact Flush. constructor. }
 exact (DUTQueueDequeueControl.control_value _ _ _ _ _ h t r false f 311%num (Fuint 2)
   (from_nat 2 (if f then 0 else Nat.modulo (t+QueueRingControlAlgebra.dequeue h t r false) 4))
   H T W (certDequeueControl snap) (or_intror (or_introl Logic.eq_refl))).
Qed.
End Source.
Print Assumptions update.
End CSRPortPCQueueRead.
