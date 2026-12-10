From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ForwardingWriterMatchCone DUTISUOperandNodes DUTISUOperandTypes DUTISUOperandFrontier DUTISUOperandView TypeFlowCertificates OriginalALUAssertion ReferenceAddPathTypeMembers EffectiveWriteIntent.
Module DUTForwardingWriterMatchBindings.
Lemma members0 : List.Forall (fun st=>List.In st dut_isu_operand_statements) ForwardingWriterMatchCone.ForwardingWriterMatchCone.nodes0.
Proof.
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 9 (erefl true)).
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 6 (erefl true)).
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 7 (erefl true)).
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 8 (erefl true)).
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 10 (erefl true)).
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 14 (erefl true)).
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 15 (erefl true)).
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 22 (erefl true)).
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 23 (erefl true)).
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 24 (erefl true)).
 constructor.
Qed.
Lemma members1 : List.Forall (fun st=>List.In st dut_isu_operand_statements) ForwardingWriterMatchCone.ForwardingWriterMatchCone.nodes1.
Proof.
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 9 (erefl true)).
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 74 (erefl true)).
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 75 (erefl true)).
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 76 (erefl true)).
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 77 (erefl true)).
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 78 (erefl true)).
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 79 (erefl true)).
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 86 (erefl true)).
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 87 (erefl true)).
 constructor.
 - exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 88 (erefl true)).
 constructor.
Qed.
Lemma member right st : List.In st (ForwardingWriterMatchCone.ForwardingWriterMatchCone.nodes right) -> List.In st dut_isu_operand_statements.
Proof. destruct right; intro Member.
 - exact ((proj1 (List.Forall_forall _ _) members1) st Member).
 - exact ((proj1 (List.Forall_forall _ _) members0) st Member).
Qed.
Lemma equations {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) right :
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view)) (ForwardingWriterMatchCone.ForwardingWriterMatchCone.nodes right).
Proof.
 apply List.Forall_forall. intros st Member.
 have Old:=member right st Member.
 have All:=dut_isu_operand_view_equations choices phase previous inputs states view.
 exact ((proj1 (List.Forall_forall _ _) All) st Old).
Qed.
Definition bit_targets : seq VarOrder.T := [::46202%num;46205%num;46200%num].
Lemma bit_certificate : check_type_targets bit_targets (Fuint 1)
 (propagate_node_types dut_isu_operand_type_nodes (frontier_type_table dut_isu_operand_type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma bit_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier bit_targets -> TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 apply (checked_type_targets_sound dut_isu_operand_type_frontier dut_isu_operand_type_nodes bit_targets (Fuint 1) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact (isu_operand_frontier_types_in_view choices phase previous inputs states view).
 - exact (formal_node_equations_give_type_equations choices phase [::] _ _ _ (dut_isu_operand_view_equations choices phase previous inputs states view)).
 - exact bit_certificate.
Qed.
Lemma frontier_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) dut_isu_operand_type_frontier -> TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 intro Member. have Facts:=isu_operand_frontier_types_in_view choices phase previous inputs states view.
 exact ((proj1 (List.Forall_forall _ _) Facts) _ Member).
Qed.
Lemma bit_46202 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 exists bit,Store.acc (46202%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit].
Proof.
 apply (EffectiveWriteIntent.EffectiveWriteIntent.node_bit view (46202%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46223%num)) (@Eref VarOrder.T (46222%num)))).
 - apply OriginalALUAssertion.snode_is_pending. apply dut_isu_operand_member.
   exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 13 (erefl true)).
 - apply bit_type. unfold bit_targets. left; reflexivity.
Qed.
Lemma bit_46205 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 exists bit,Store.acc (46205%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit].
Proof.
 apply (EffectiveWriteIntent.EffectiveWriteIntent.node_bit view (46205%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46213%num)) (@Eref VarOrder.T (8029%num)))).
 - apply OriginalALUAssertion.snode_is_pending. apply dut_isu_operand_member.
   exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 21 (erefl true)).
 - apply bit_type. unfold bit_targets. right; left; reflexivity.
Qed.
Lemma bit_46200 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 exists bit,Store.acc (46200%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit].
Proof.
 apply (EffectiveWriteIntent.EffectiveWriteIntent.node_bit view (46200%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46210%num)) (@Eref VarOrder.T (8029%num)))).
 - apply OriginalALUAssertion.snode_is_pending. apply dut_isu_operand_member.
   exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 85 (erefl true)).
 - apply bit_type. unfold bit_targets. right; right; left; reflexivity.
Qed.
Print Assumptions equations.
Print Assumptions bit_46202.
Print Assumptions bit_46205.
Print Assumptions bit_46200.
End DUTForwardingWriterMatchBindings.
