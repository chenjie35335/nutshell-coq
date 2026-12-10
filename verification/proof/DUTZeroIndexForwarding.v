From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import TypeFlowCertificates OriginalALUAssertion ActualFlatEdgeView DUTISUOperandNodes DUTISUOperandTypes DUTISUOperandFrontier DUTISUOperandView NonForwardableFUSemantics ParameterizedRFTransitionCone ReferenceAddPathTypeMembers.
Module DUTZeroIndexForwarding.
Definition targets : seq VarOrder.T := [::8029%num;46006%num;46007%num;46046%num;46130%num;46181%num;46199%num;46200%num;46203%num;46204%num;46205%num;46207%num;46208%num;46209%num;46210%num;46211%num;46212%num;46213%num;46214%num;46215%num;46216%num;46217%num;46218%num;46219%num;46220%num;46221%num].
Lemma certificate : check_type_targets targets (Fuint 1)
 (propagate_node_types dut_isu_operand_type_nodes (frontier_type_table dut_isu_operand_type_frontier)) = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma target_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
Proof.
 apply (checked_type_targets_sound dut_isu_operand_type_frontier dut_isu_operand_type_nodes targets (Fuint 1) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact (isu_operand_frontier_types_in_view choices phase previous inputs states view).
 - exact (formal_node_equations_give_type_equations choices phase [::] _ _ _ (dut_isu_operand_view_equations choices phase previous inputs states view)).
 - exact certificate.
Qed.
Theorem zero_disables_46007 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8099%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = zeros 5 ->
 Store.acc (46007%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::false].
Proof.
 intro Zero.
 have SourceType : TE.vtyp (8099%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5.
 { have Front:=isu_operand_frontier_types_in_view choices phase previous inputs states view.
 unfold frontier_type_facts in Front.
 exact ((proj1 (List.Forall_forall _ _) Front) (8099%num,Fuint 5) ltac:(unfold isu_operand_frontier_type_frontier; simpl; tauto)). }
 have Equation46221:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46221%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (8099%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(apply OriginalALUAssertion.snode_is_pending; apply dut_isu_operand_member; change (List.In NutCoreModel.lo_module_0_stmt_16227 dut_isu_operand_statements); exact (type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 6 (erefl true))).
 have [_ Value46221]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (46221%num) _ Equation46221 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value46221. cbn [LoFirrtl.type_of_fexpr] in Value46221.
 rewrite SourceType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Zero in Value46221.
 change (Store.acc (46221%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::false]) in Value46221.
 have Equation46219:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46219%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46221%num)) (@Eref VarOrder.T (46220%num))) ltac:(apply OriginalALUAssertion.snode_is_pending; apply dut_isu_operand_member; change (List.In NutCoreModel.lo_module_0_stmt_16229 dut_isu_operand_statements); exact (type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 8 (erefl true))).
 have [_ Value46219]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (46219%num) _ Equation46219 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value46219. cbn [LoFirrtl.type_of_fexpr] in Value46219.
 have Type46221:=target_type view (46221%num) ltac:(unfold targets; simpl; tauto).
 have Type46220:=target_type view (46220%num) ltac:(unfold targets; simpl; tauto).
 rewrite Type46221 Type46220 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Value46221 in Value46219.
 change (Store.acc (46219%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) [::false] (Store.acc (46220%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in Value46219.
 rewrite NonForwardableFUSemantics.NonForwardableFUSemantics.fit_false_and_any_word in Value46219.
 have Equation46207:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46207%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46219%num)) (@Eref VarOrder.T (46046%num))) ltac:(apply OriginalALUAssertion.snode_is_pending; apply dut_isu_operand_member; change (List.In NutCoreModel.lo_module_0_stmt_16230 dut_isu_operand_statements); exact (type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 10 (erefl true))).
 have [_ Value46207]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (46207%num) _ Equation46207 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value46207. cbn [LoFirrtl.type_of_fexpr] in Value46207.
 have Type46219:=target_type view (46219%num) ltac:(unfold targets; simpl; tauto).
 have Type46046:=target_type view (46046%num) ltac:(unfold targets; simpl; tauto).
 rewrite Type46219 Type46046 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Value46219 in Value46207.
 change (Store.acc (46207%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) [::false] (Store.acc (46046%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in Value46207.
 rewrite NonForwardableFUSemantics.NonForwardableFUSemantics.fit_false_and_any_word in Value46207.
 have Equation46007:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46007%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46207%num)) (@Eref VarOrder.T (46209%num))) ltac:(apply OriginalALUAssertion.snode_is_pending; apply dut_isu_operand_member; change (List.In NutCoreModel.lo_module_0_stmt_16244 dut_isu_operand_statements); exact (type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 15 (erefl true))).
 have [_ Value46007]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (46007%num) _ Equation46007 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value46007. cbn [LoFirrtl.type_of_fexpr] in Value46007.
 have Type46207:=target_type view (46207%num) ltac:(unfold targets; simpl; tauto).
 have Type46209:=target_type view (46209%num) ltac:(unfold targets; simpl; tauto).
 rewrite Type46207 Type46209 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Value46207 in Value46007.
 change (Store.acc (46007%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) [::false] (Store.acc (46209%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in Value46007.
 rewrite NonForwardableFUSemantics.NonForwardableFUSemantics.fit_false_and_any_word in Value46007.
 exact Value46007.
Qed.
Print Assumptions zero_disables_46007.
Theorem zero_disables_46181 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8099%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = zeros 5 ->
 Store.acc (46181%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::false].
Proof.
 intro Zero.
 have SourceType : TE.vtyp (8099%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5.
 { have Front:=isu_operand_frontier_types_in_view choices phase previous inputs states view.
 unfold frontier_type_facts in Front.
 exact ((proj1 (List.Forall_forall _ _) Front) (8099%num,Fuint 5) ltac:(unfold isu_operand_frontier_type_frontier; simpl; tauto)). }
 have Equation46215:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46215%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (8099%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(apply OriginalALUAssertion.snode_is_pending; apply dut_isu_operand_member; change (List.In NutCoreModel.lo_module_0_stmt_16235 dut_isu_operand_statements); exact (type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 18 (erefl true))).
 have [_ Value46215]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (46215%num) _ Equation46215 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value46215. cbn [LoFirrtl.type_of_fexpr] in Value46215.
 rewrite SourceType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Zero in Value46215.
 change (Store.acc (46215%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::false]) in Value46215.
 have Equation46213:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46213%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46215%num)) (@Eref VarOrder.T (46214%num))) ltac:(apply OriginalALUAssertion.snode_is_pending; apply dut_isu_operand_member; change (List.In NutCoreModel.lo_module_0_stmt_16237 dut_isu_operand_statements); exact (type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 20 (erefl true))).
 have [_ Value46213]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (46213%num) _ Equation46213 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value46213. cbn [LoFirrtl.type_of_fexpr] in Value46213.
 have Type46215:=target_type view (46215%num) ltac:(unfold targets; simpl; tauto).
 have Type46214:=target_type view (46214%num) ltac:(unfold targets; simpl; tauto).
 rewrite Type46215 Type46214 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Value46215 in Value46213.
 change (Store.acc (46213%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) [::false] (Store.acc (46214%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in Value46213.
 rewrite NonForwardableFUSemantics.NonForwardableFUSemantics.fit_false_and_any_word in Value46213.
 have Equation46205:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46205%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46213%num)) (@Eref VarOrder.T (8029%num))) ltac:(apply OriginalALUAssertion.snode_is_pending; apply dut_isu_operand_member; change (List.In NutCoreModel.lo_module_0_stmt_16238 dut_isu_operand_statements); exact (type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 21 (erefl true))).
 have [_ Value46205]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (46205%num) _ Equation46205 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value46205. cbn [LoFirrtl.type_of_fexpr] in Value46205.
 have Type46213:=target_type view (46213%num) ltac:(unfold targets; simpl; tauto).
 have Type8029:=target_type view (8029%num) ltac:(unfold targets; simpl; tauto).
 rewrite Type46213 Type8029 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Value46213 in Value46205.
 change (Store.acc (46205%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) [::false] (Store.acc (8029%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in Value46205.
 rewrite NonForwardableFUSemantics.NonForwardableFUSemantics.fit_false_and_any_word in Value46205.
 have Equation46181:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46181%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46205%num)) (@Eref VarOrder.T (46204%num))) ltac:(apply OriginalALUAssertion.snode_is_pending; apply dut_isu_operand_member; change (List.In NutCoreModel.lo_module_0_stmt_16249 dut_isu_operand_statements); exact (type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 24 (erefl true))).
 have [_ Value46181]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (46181%num) _ Equation46181 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value46181. cbn [LoFirrtl.type_of_fexpr] in Value46181.
 have Type46205:=target_type view (46205%num) ltac:(unfold targets; simpl; tauto).
 have Type46204:=target_type view (46204%num) ltac:(unfold targets; simpl; tauto).
 rewrite Type46205 Type46204 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Value46205 in Value46181.
 change (Store.acc (46181%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) [::false] (Store.acc (46204%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in Value46181.
 rewrite NonForwardableFUSemantics.NonForwardableFUSemantics.fit_false_and_any_word in Value46181.
 exact Value46181.
Qed.
Print Assumptions zero_disables_46181.
Theorem zero_disables_46006 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8098%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = zeros 5 ->
 Store.acc (46006%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::false].
Proof.
 intro Zero.
 have SourceType : TE.vtyp (8098%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5.
 { have Front:=isu_operand_frontier_types_in_view choices phase previous inputs states view.
 unfold frontier_type_facts in Front.
 exact ((proj1 (List.Forall_forall _ _) Front) (8098%num,Fuint 5) ltac:(unfold isu_operand_frontier_type_frontier; simpl; tauto)). }
 have Equation46218:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46218%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (8098%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(apply OriginalALUAssertion.snode_is_pending; apply dut_isu_operand_member; change (List.In NutCoreModel.lo_module_0_stmt_16231 dut_isu_operand_statements); exact (type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 74 (erefl true))).
 have [_ Value46218]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (46218%num) _ Equation46218 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value46218. cbn [LoFirrtl.type_of_fexpr] in Value46218.
 rewrite SourceType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Zero in Value46218.
 change (Store.acc (46218%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::false]) in Value46218.
 have Equation46216:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46216%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46218%num)) (@Eref VarOrder.T (46217%num))) ltac:(apply OriginalALUAssertion.snode_is_pending; apply dut_isu_operand_member; change (List.In NutCoreModel.lo_module_0_stmt_16233 dut_isu_operand_statements); exact (type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 76 (erefl true))).
 have [_ Value46216]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (46216%num) _ Equation46216 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value46216. cbn [LoFirrtl.type_of_fexpr] in Value46216.
 have Type46218:=target_type view (46218%num) ltac:(unfold targets; simpl; tauto).
 have Type46217:=target_type view (46217%num) ltac:(unfold targets; simpl; tauto).
 rewrite Type46218 Type46217 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Value46218 in Value46216.
 change (Store.acc (46216%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) [::false] (Store.acc (46217%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in Value46216.
 rewrite NonForwardableFUSemantics.NonForwardableFUSemantics.fit_false_and_any_word in Value46216.
 have Equation46203:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46203%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46216%num)) (@Eref VarOrder.T (46046%num))) ltac:(apply OriginalALUAssertion.snode_is_pending; apply dut_isu_operand_member; change (List.In NutCoreModel.lo_module_0_stmt_16234 dut_isu_operand_statements); exact (type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 77 (erefl true))).
 have [_ Value46203]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (46203%num) _ Equation46203 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value46203. cbn [LoFirrtl.type_of_fexpr] in Value46203.
 have Type46216:=target_type view (46216%num) ltac:(unfold targets; simpl; tauto).
 have Type46046:=target_type view (46046%num) ltac:(unfold targets; simpl; tauto).
 rewrite Type46216 Type46046 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Value46216 in Value46203.
 change (Store.acc (46203%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) [::false] (Store.acc (46046%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in Value46203.
 rewrite NonForwardableFUSemantics.NonForwardableFUSemantics.fit_false_and_any_word in Value46203.
 have Equation46006:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46006%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46203%num)) (@Eref VarOrder.T (46208%num))) ltac:(apply OriginalALUAssertion.snode_is_pending; apply dut_isu_operand_member; change (List.In NutCoreModel.lo_module_0_stmt_16246 dut_isu_operand_statements); exact (type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 79 (erefl true))).
 have [_ Value46006]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (46006%num) _ Equation46006 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value46006. cbn [LoFirrtl.type_of_fexpr] in Value46006.
 have Type46203:=target_type view (46203%num) ltac:(unfold targets; simpl; tauto).
 have Type46208:=target_type view (46208%num) ltac:(unfold targets; simpl; tauto).
 rewrite Type46203 Type46208 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Value46203 in Value46006.
 change (Store.acc (46006%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) [::false] (Store.acc (46208%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in Value46006.
 rewrite NonForwardableFUSemantics.NonForwardableFUSemantics.fit_false_and_any_word in Value46006.
 exact Value46006.
Qed.
Print Assumptions zero_disables_46006.
Theorem zero_disables_46130 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8098%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = zeros 5 ->
 Store.acc (46130%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::false].
Proof.
 intro Zero.
 have SourceType : TE.vtyp (8098%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5.
 { have Front:=isu_operand_frontier_types_in_view choices phase previous inputs states view.
 unfold frontier_type_facts in Front.
 exact ((proj1 (List.Forall_forall _ _) Front) (8098%num,Fuint 5) ltac:(unfold isu_operand_frontier_type_frontier; simpl; tauto)). }
 have Equation46212:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46212%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (8098%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(apply OriginalALUAssertion.snode_is_pending; apply dut_isu_operand_member; change (List.In NutCoreModel.lo_module_0_stmt_16239 dut_isu_operand_statements); exact (type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 82 (erefl true))).
 have [_ Value46212]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (46212%num) _ Equation46212 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value46212. cbn [LoFirrtl.type_of_fexpr] in Value46212.
 rewrite SourceType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Zero in Value46212.
 change (Store.acc (46212%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::false]) in Value46212.
 have Equation46210:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46210%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46212%num)) (@Eref VarOrder.T (46211%num))) ltac:(apply OriginalALUAssertion.snode_is_pending; apply dut_isu_operand_member; change (List.In NutCoreModel.lo_module_0_stmt_16241 dut_isu_operand_statements); exact (type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 84 (erefl true))).
 have [_ Value46210]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (46210%num) _ Equation46210 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value46210. cbn [LoFirrtl.type_of_fexpr] in Value46210.
 have Type46212:=target_type view (46212%num) ltac:(unfold targets; simpl; tauto).
 have Type46211:=target_type view (46211%num) ltac:(unfold targets; simpl; tauto).
 rewrite Type46212 Type46211 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Value46212 in Value46210.
 change (Store.acc (46210%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) [::false] (Store.acc (46211%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in Value46210.
 rewrite NonForwardableFUSemantics.NonForwardableFUSemantics.fit_false_and_any_word in Value46210.
 have Equation46200:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46200%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46210%num)) (@Eref VarOrder.T (8029%num))) ltac:(apply OriginalALUAssertion.snode_is_pending; apply dut_isu_operand_member; change (List.In NutCoreModel.lo_module_0_stmt_16242 dut_isu_operand_statements); exact (type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 85 (erefl true))).
 have [_ Value46200]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (46200%num) _ Equation46200 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value46200. cbn [LoFirrtl.type_of_fexpr] in Value46200.
 have Type46210:=target_type view (46210%num) ltac:(unfold targets; simpl; tauto).
 have Type8029:=target_type view (8029%num) ltac:(unfold targets; simpl; tauto).
 rewrite Type46210 Type8029 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Value46210 in Value46200.
 change (Store.acc (46200%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) [::false] (Store.acc (8029%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in Value46200.
 rewrite NonForwardableFUSemantics.NonForwardableFUSemantics.fit_false_and_any_word in Value46200.
 have Equation46130:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46130%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46200%num)) (@Eref VarOrder.T (46199%num))) ltac:(apply OriginalALUAssertion.snode_is_pending; apply dut_isu_operand_member; change (List.In NutCoreModel.lo_module_0_stmt_16252 dut_isu_operand_statements); exact (type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements 88 (erefl true))).
 have [_ Value46130]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (46130%num) _ Equation46130 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value46130. cbn [LoFirrtl.type_of_fexpr] in Value46130.
 have Type46200:=target_type view (46200%num) ltac:(unfold targets; simpl; tauto).
 have Type46199:=target_type view (46199%num) ltac:(unfold targets; simpl; tauto).
 rewrite Type46200 Type46199 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Value46200 in Value46130.
 change (Store.acc (46130%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) [::false] (Store.acc (46199%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in Value46130.
 rewrite NonForwardableFUSemantics.NonForwardableFUSemantics.fit_false_and_any_word in Value46130.
 exact Value46130.
Qed.
Print Assumptions zero_disables_46130.
End DUTZeroIndexForwarding.
