From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone OperandForwardMux OperandMaskedNode DUTISUOperandNodes DUTISUOperandView DUTISUOperandFrontier DUTOperandPayloadTypes ActualFlatEdgeView.

Lemma masked_equation_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink body :
 List.In (@Snode VarOrder.T sink body) dut_isu_operand_statements ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) sink body.
Proof.
 move=> Member. exact (proj1 (List.Forall_forall _ _) (dut_isu_operand_view_equations choices phase previous inputs states view) _ Member).
Qed.
Theorem masked_46139_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) enabled :
 Store.acc (46144%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::enabled] ->
 Store.acc (46139%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = operand_mask64 enabled (Store.acc (46143%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Guard.
 have E : firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (46139%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (46144%num)) (@Eref VarOrder.T (46143%num)) (@Econst VarOrder.T (Fuint 1) [::false])).
 { apply masked_equation_in_view. cbn[dut_isu_operand_statements List.In];tauto. }
 have T : TE.vtyp (46143%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 {
 apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto.
}
 exact (proj2 (operand_masked_node choices phase [::] _ _ (46139%num) (46144%num) (46143%num) enabled E T Guard)).
Qed.
Print Assumptions masked_46139_in_view.
Theorem masked_46138_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) enabled :
 Store.acc (46007%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::enabled] ->
 Store.acc (46138%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = operand_mask64 enabled (Store.acc (8017%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Guard.
 have E : firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (46138%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (46007%num)) (@Eref VarOrder.T (8017%num)) (@Econst VarOrder.T (Fuint 1) [::false])).
 { apply masked_equation_in_view. cbn[dut_isu_operand_statements List.In];tauto. }
 have T : TE.vtyp (8017%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 {
 exact (proj1 (List.Forall_forall _ _) (isu_operand_frontier_types_in_view choices phase previous inputs states view) (8017%num,Fuint 64) (ltac:(cbn[isu_operand_frontier_type_frontier List.In];tauto))).
}
 exact (proj2 (operand_masked_node choices phase [::] _ _ (46138%num) (46007%num) (8017%num) enabled E T Guard)).
Qed.
Print Assumptions masked_46138_in_view.
Theorem masked_46136_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) enabled :
 Store.acc (46142%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::enabled] ->
 Store.acc (46136%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = operand_mask64 enabled (Store.acc (8025%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Guard.
 have E : firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (46136%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (46142%num)) (@Eref VarOrder.T (8025%num)) (@Econst VarOrder.T (Fuint 1) [::false])).
 { apply masked_equation_in_view. cbn[dut_isu_operand_statements List.In];tauto. }
 have T : TE.vtyp (8025%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 {
 exact (proj1 (List.Forall_forall _ _) (isu_operand_frontier_types_in_view choices phase previous inputs states view) (8025%num,Fuint 64) (ltac:(cbn[isu_operand_frontier_type_frontier List.In];tauto))).
}
 exact (proj2 (operand_masked_node choices phase [::] _ _ (46136%num) (46142%num) (8025%num) enabled E T Guard)).
Qed.
Print Assumptions masked_46136_in_view.
Theorem masked_46134_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) enabled :
 Store.acc (46141%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::enabled] ->
 Store.acc (46134%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = operand_mask64 enabled (Store.acc (46140%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Guard.
 have E : firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (46134%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (46141%num)) (@Eref VarOrder.T (46140%num)) (@Econst VarOrder.T (Fuint 1) [::false])).
 { apply masked_equation_in_view. cbn[dut_isu_operand_statements List.In];tauto. }
 have T : TE.vtyp (46140%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 {
 apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto.
}
 exact (proj2 (operand_masked_node choices phase [::] _ _ (46134%num) (46141%num) (46140%num) enabled E T Guard)).
Qed.
Print Assumptions masked_46134_in_view.
Theorem masked_46089_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) enabled :
 Store.acc (46093%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::enabled] ->
 Store.acc (46089%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = operand_mask64 enabled (Store.acc (8088%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Guard.
 have E : firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (46089%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (46093%num)) (@Eref VarOrder.T (8088%num)) (@Econst VarOrder.T (Fuint 1) [::false])).
 { apply masked_equation_in_view. cbn[dut_isu_operand_statements List.In];tauto. }
 have T : TE.vtyp (8088%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 {
 exact (proj1 (List.Forall_forall _ _) (isu_operand_frontier_types_in_view choices phase previous inputs states view) (8088%num,Fuint 64) (ltac:(cbn[isu_operand_frontier_type_frontier List.In];tauto))).
}
 exact (proj2 (operand_masked_node choices phase [::] _ _ (46089%num) (46093%num) (8088%num) enabled E T Guard)).
Qed.
Print Assumptions masked_46089_in_view.
Theorem masked_46088_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) enabled :
 Store.acc (46006%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::enabled] ->
 Store.acc (46088%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = operand_mask64 enabled (Store.acc (8017%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Guard.
 have E : firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (46088%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (46006%num)) (@Eref VarOrder.T (8017%num)) (@Econst VarOrder.T (Fuint 1) [::false])).
 { apply masked_equation_in_view. cbn[dut_isu_operand_statements List.In];tauto. }
 have T : TE.vtyp (8017%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 {
 exact (proj1 (List.Forall_forall _ _) (isu_operand_frontier_types_in_view choices phase previous inputs states view) (8017%num,Fuint 64) (ltac:(cbn[isu_operand_frontier_type_frontier List.In];tauto))).
}
 exact (proj2 (operand_masked_node choices phase [::] _ _ (46088%num) (46006%num) (8017%num) enabled E T Guard)).
Qed.
Print Assumptions masked_46088_in_view.
Theorem masked_46086_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) enabled :
 Store.acc (46092%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::enabled] ->
 Store.acc (46086%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = operand_mask64 enabled (Store.acc (8025%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Guard.
 have E : firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (46086%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (46092%num)) (@Eref VarOrder.T (8025%num)) (@Econst VarOrder.T (Fuint 1) [::false])).
 { apply masked_equation_in_view. cbn[dut_isu_operand_statements List.In];tauto. }
 have T : TE.vtyp (8025%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 {
 exact (proj1 (List.Forall_forall _ _) (isu_operand_frontier_types_in_view choices phase previous inputs states view) (8025%num,Fuint 64) (ltac:(cbn[isu_operand_frontier_type_frontier List.In];tauto))).
}
 exact (proj2 (operand_masked_node choices phase [::] _ _ (46086%num) (46092%num) (8025%num) enabled E T Guard)).
Qed.
Print Assumptions masked_46086_in_view.
Theorem masked_46084_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) enabled :
 Store.acc (46091%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::enabled] ->
 Store.acc (46084%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = operand_mask64 enabled (Store.acc (46090%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Guard.
 have E : firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (46084%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (46091%num)) (@Eref VarOrder.T (46090%num)) (@Econst VarOrder.T (Fuint 1) [::false])).
 { apply masked_equation_in_view. cbn[dut_isu_operand_statements List.In];tauto. }
 have T : TE.vtyp (46090%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 {
 apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto.
}
 exact (proj2 (operand_masked_node choices phase [::] _ _ (46084%num) (46091%num) (46090%num) enabled E T Guard)).
Qed.
Print Assumptions masked_46084_in_view.
