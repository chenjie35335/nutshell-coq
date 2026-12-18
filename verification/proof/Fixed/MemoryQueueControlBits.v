From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows
 CheckerSnapshot ActualEdgeSnapshot MemoryQueueOccupancyCone MemoryQueueControlTypes.
Module MemoryQueueControlBits.
Module T := MemoryQueueControlTypes.MemoryQueueControlTypes.
Module O := MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.
Module B := ActualEdgeSnapshot.ActualEdgeSnapshot.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Export SharedCircuitAliases.ExportCircuit.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Definition source (read pushed:bool) := if read then
 (if pushed then 11057%num else 11055%num) else
 (if pushed then 10987%num else 10985%num).
Definition target read pushed := if pushed then O.push read else O.pop read.
Lemma selected read pushed :
 List.In (@Snode VarOrder.T (target read pushed) (@Eref VarOrder.T (source read pushed))) (T.nodes read).
Proof. destruct read,pushed; vm_compute; repeat (first [left; reflexivity|right]). Qed.
Lemma listed read pushed : List.In (target read pushed) (T.targets read).
Proof. destruct read,pushed; vm_compute; repeat (first [left; reflexivity|right]). Qed.
Lemma full_listed read : List.In (O.full read) (T.registers read).
Proof. destruct read; by left. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Theorem bit {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) read pushed :
 exists b, Store.acc (target read pushed) (lane_store view) = [::b].
Proof.
 have Snap := B.snap view.
 apply (B.node_bit view (target read pushed) (@Eref VarOrder.T (source read pushed))).
 - apply snode_is_pending. exact (T.member read _ (selected read pushed)).
 - exact (T.typed Snap read _ (listed read pushed)).
Qed.
Theorem frontier {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) read filled :
 Store.acc (O.full read) (lane_store view) = [::filled] ->
 exists pushed popped, V.frontier_facts (view_types view) (lane_store view)
 (O.frontier read filled pushed popped).
Proof.
 move=> Full. have Snap := B.snap view.
 have [pushed Push] := bit view read true.
 have [popped Pop] := bit view read false.
 exists pushed,popped. unfold V.frontier_facts,O.frontier.
 constructor.
 - split; last exact Full.
   exact (wire Snap _ 1 (N.all_list_member _ _ _ _ (T.wires read) (full_listed read))).
 - constructor.
   + split; [exact (T.typed Snap read _ (listed read true))|exact Push].
   + constructor; last constructor.
     split; [exact (T.typed Snap read _ (listed read false))|exact Pop].
Qed.
Print Assumptions frontier.
End MemoryQueueControlBits.
