From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ActualFlatEdgeView DUTISUOperandTypes DUTISUOperandFrontier DUTISUOperandNodes DUTISUOperandView DUTOperandSelectorGeneral EffectiveWriteIntent DUTQueueOperandIssueWire.
Module DUTOperandSelectorGeneralView.


Definition flag_targets : seq VarOrder.T := [::46007%num;46181%num;46006%num;46130%num].
Lemma flag_certificate : check_type_targets flag_targets (Fuint 1)
 (propagate_node_types dut_isu_operand_type_nodes (frontier_type_table dut_isu_operand_type_frontier)) = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.pending NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.reg_ids NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.type_env.
Lemma flag_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id flag_targets -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 apply (checked_type_targets_sound dut_isu_operand_type_frontier dut_isu_operand_type_nodes flag_targets (Fuint 1) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact (isu_operand_frontier_types_in_view choices phase previous inputs states view).
 - exact (formal_node_equations_give_type_equations choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) dut_isu_operand_type_nodes
 (dut_isu_operand_view_equations choices phase previous inputs states view)).
 - exact flag_certificate.
Qed.
Lemma flag_46007_bit {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 exists bit, Store.acc (46007%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::bit].
Proof.
 apply (EffectiveWriteIntent.EffectiveWriteIntent.node_bit view (46007%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46207%num)) (@Eref VarOrder.T (46209%num)))).
 - apply OriginalALUAssertion.snode_is_pending. apply dut_isu_operand_member.
   change (List.In lo_module_0_stmt_16244 dut_isu_operand_statements).
   unfold dut_isu_operand_statements. do 15 right. left. reflexivity.
 - apply flag_type. cbn [flag_targets List.In]; tauto.
Qed.
Lemma flag_46181_bit {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 exists bit, Store.acc (46181%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::bit].
Proof.
 apply (EffectiveWriteIntent.EffectiveWriteIntent.node_bit view (46181%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46205%num)) (@Eref VarOrder.T (46204%num)))).
 - apply OriginalALUAssertion.snode_is_pending. apply dut_isu_operand_member.
   change (List.In lo_module_0_stmt_16249 dut_isu_operand_statements).
   unfold dut_isu_operand_statements. do 24 right. left. reflexivity.
 - apply flag_type. cbn [flag_targets List.In]; tauto.
Qed.
Lemma flag_46006_bit {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 exists bit, Store.acc (46006%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::bit].
Proof.
 apply (EffectiveWriteIntent.EffectiveWriteIntent.node_bit view (46006%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46203%num)) (@Eref VarOrder.T (46208%num)))).
 - apply OriginalALUAssertion.snode_is_pending. apply dut_isu_operand_member.
   change (List.In lo_module_0_stmt_16246 dut_isu_operand_statements).
   unfold dut_isu_operand_statements. do 79 right. left. reflexivity.
 - apply flag_type. cbn [flag_targets List.In]; tauto.
Qed.
Lemma flag_46130_bit {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 exists bit, Store.acc (46130%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::bit].
Proof.
 apply (EffectiveWriteIntent.EffectiveWriteIntent.node_bit view (46130%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46200%num)) (@Eref VarOrder.T (46199%num)))).
 - apply OriginalALUAssertion.snode_is_pending. apply dut_isu_operand_member.
   change (List.In lo_module_0_stmt_16252 dut_isu_operand_statements).
   unfold dut_isu_operand_statements. do 88 right. left. reflexivity.
 - apply flag_type. cbn [flag_targets List.In]; tauto.
Qed.
Lemma kind_8103_bit {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 exists bit, Store.acc (8103%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::bit].
Proof.
 have Equation := DUTQueueOperandIssueWire.QueueOperandIssueWire.issue_reference view (8103%num) (1216%num) 1
 ltac:(cbn [DUTQueueOperandIssueWire.QueueOperandIssueWire.issue_connections List.In]; tauto)
 ltac:(cbn [DUTQueueOperandIssueTypes.queue_operand_issue_type_frontier List.In]; tauto).
 apply EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit. by rewrite Equation ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma kind_8102_bit {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 exists bit, Store.acc (8102%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::bit].
Proof.
 have Equation := DUTQueueOperandIssueWire.QueueOperandIssueWire.issue_reference view (8102%num) (1214%num) 1
 ltac:(cbn [DUTQueueOperandIssueWire.QueueOperandIssueWire.issue_connections List.In]; tauto)
 ltac:(cbn [DUTQueueOperandIssueTypes.queue_operand_issue_type_frontier List.In]; tauto).
 apply EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit. by rewrite Equation ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Theorem actual_frontiers {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 exists kind1 ex1 wb1 kind2 ex2 wb2,
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (NutProof.DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.left_frontier kind1 ex1 wb1) /\
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (NutProof.DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.right_frontier kind2 ex2 wb2).
Proof.
 have [k1 K1] := kind_8103_bit view.
 have [k2 K2] := kind_8102_bit view.
 have [e1 E1] := flag_46007_bit view.
 have [w1 W1] := flag_46181_bit view.
 have [e2 E2] := flag_46006_bit view.
 have [w2 W2] := flag_46130_bit view.
 exists k1,e1,w1,k2,e2,w2.
 have T1 := DUTQueueOperandIssueWire.QueueOperandIssueWire.issue_wire_type view (8103%num) 1 ltac:(cbn [DUTQueueOperandIssueTypes.queue_operand_issue_type_frontier List.In]; tauto).
 have T2 := DUTQueueOperandIssueWire.QueueOperandIssueWire.issue_wire_type view (8102%num) 1 ltac:(cbn [DUTQueueOperandIssueTypes.queue_operand_issue_type_frontier List.In]; tauto).
 have TE1 := flag_type view (46007%num) ltac:(cbn [flag_targets List.In]; tauto).
 have TW1 := flag_type view (46181%num) ltac:(cbn [flag_targets List.In]; tauto).
 have TE2 := flag_type view (46006%num) ltac:(cbn [flag_targets List.In]; tauto).
 have TW2 := flag_type view (46130%num) ltac:(cbn [flag_targets List.In]; tauto).
 split; unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts, NutProof.DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.left_frontier, NutProof.DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.right_frontier;
 repeat (apply List.Forall_cons; [split; assumption|]); constructor.
Qed.
Print Assumptions actual_frontiers.
End DUTOperandSelectorGeneralView.
