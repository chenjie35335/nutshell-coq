From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion DUTIssueInstructionContract.
Module DUTQueueInstructionLink.
Definition statement := @Sfcnct VarOrder.T (8378%num) (@Eref VarOrder.T (8142%num)).
Lemma at_position : nth (@Sskip VarOrder.T) (segment_source_table 129) 69 = statement.
Proof. vm_compute. reflexivity. Qed.
Lemma position_bound : 69 < size (segment_source_table 129).
Proof. vm_compute. reflexivity. Qed.
Lemma segment_present : type_source_has_leaf 129 segment_source_tree=true.
Proof. vm_compute. reflexivity. Qed.
Lemma kept : x0_pending_filter statement=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids segment_source_table segment_source_tree.
Lemma pending : List.In statement (OX_C.pending lo_module_0_stmts).
Proof.
 unfold OX_C.pending. apply List.filter_In. split.
 - rewrite <-segment_source_denote.
   apply (type_source_leaf_inclusion segment_source_table segment_source_tree 129 segment_present).
   rewrite <-at_position. exact (type_source_nth_member (@Sskip VarOrder.T) _ _ position_bound).
 - exact kept.
Qed.
Lemma instruction_link {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8378%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (8142%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection; first exact pending.
 apply DUTIssueInstructionContract.DUTIssueInstructionContract.instruction_type. right. by left.
Qed.
Print Assumptions instruction_link.
End DUTQueueInstructionLink.
