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
From NutFixed Require Import QueueRingActualControlAlgebra QueueRingControlAlgebra QueueRingWrittenAlgebra
 CSRPortPCQueueRead CSRPortPCQueueWrite CSRPortPCQueueIssue CSRPortPCQueuePorts CSRPortPCFIFO.
Module CSRPortPCQueueCurrent.
Import CheckerRows.CheckerRows CSRPortPCQueueRead.CSRPortPCQueueRead CSRPortPCFIFO.CSRPortPCFIFO
 QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma enqueue h t v :
 QueueRingActualControlAlgebra.enqueue h t v false=delta (allow h t && v).
Proof. unfold QueueRingActualControlAlgebra.enqueue. by case:(allow h t);case:v. Qed.
Lemma dequeue h t r :
 QueueRingControlAlgebra.dequeue h t r false=delta (r && (h!=t)).
Proof. unfold QueueRingControlAlgebra.dequeue. by case:(r && (h!=t)). Qed.
Lemma bit (b:bool): ~~is_zero [::b]=b.
Proof. by case:b. Qed.
Section Input.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem controls h t:at_pointer s h t ->
 valid s h t /\
 typed te s 313%num 2 (from_nat 2 (if clear s then 0 else Nat.modulo (h+delta (push s)) 4)) /\
 typed te s 311%num 2 (from_nat 2 (if clear s then 0 else Nat.modulo (t+delta (pop s)) 4)).
Proof.
 move=> At. have [H [T _]]:=At.
 have [A [B [D E]]]:=CSRPortPCQueuePorts.CSRPortPCQueuePorts.inputs snap.
 have G:=CSRPortPCQueuePorts.CSRPortPCQueuePorts.flushed snap.
 have [Write [Pos [En [One [Two First]]]]]:=CSRPortPCQueueWrite.CSRPortPCQueueWrite.update snap h t _ _ At A B G.
 have Read:=CSRPortPCQueueRead.CSRPortPCQueueRead.update snap h t _ _ At D E G.
 have [[_ V] _]:=outputs snap h t At.
 have Live:=CSRPortPCQueueIssue.CSRPortPCQueueIssue.fired snap _ V.
 have Enabled:=f_equal (fun x=> ~~is_zero x) En. cbn beta in Enabled. rewrite bit in Enabled.
 split.
 - unfold valid,push,pop. rewrite Enabled Live. split.
   + have Safe:=QueueRingActualControlAlgebra.control_valid h t
       (CSRPortPCQueuePorts.CSRPortPCQueuePorts.valid s) false (CSRPortPCQueuePorts.CSRPortPCQueuePorts.ready s) false H T.
     rewrite enqueue in Safe. rewrite -dequeue. exact Safe.
   split;first exact Pos.
   move=> Hit. have Ok:=proj2 (elimT andP Hit). by rewrite One Two First Ok.
 split;first by rewrite /push Enabled.
 rewrite /pop Live -dequeue. exact Read.
Qed.
End Input.
Print Assumptions controls.
End CSRPortPCQueueCurrent.
