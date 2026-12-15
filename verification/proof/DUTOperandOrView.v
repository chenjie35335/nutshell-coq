From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone OperandOrNode DUTISUOperandNodes DUTISUOperandView DUTOperandPayloadTypes ActualFlatEdgeView.

Theorem or_46137_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (46137%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 DAC.fit (Fuint 64) (orB (Store.acc (46139%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) (Store.acc (46138%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))).
Proof.
 have E : firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (46137%num)
 (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46139%num)) (@Eref VarOrder.T (46138%num))).
 { apply (proj1 (List.Forall_forall _ _) (dut_isu_operand_view_equations choices phase previous inputs states view) (@Snode VarOrder.T (46137%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46139%num)) (@Eref VarOrder.T (46138%num))))).
 cbn[dut_isu_operand_statements List.In];tauto. }
 have LT : TE.vtyp (46139%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 { apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto. }
 have RT : TE.vtyp (46138%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 { apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto. }
 exact (proj2 (operand_or_node choices phase [::] _ _ (46137%num) (46139%num) (46138%num) E LT RT)).
Qed.
Print Assumptions or_46137_in_view.
Theorem or_46135_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (46135%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 DAC.fit (Fuint 64) (orB (Store.acc (46137%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) (Store.acc (46136%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))).
Proof.
 have E : firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (46135%num)
 (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46137%num)) (@Eref VarOrder.T (46136%num))).
 { apply (proj1 (List.Forall_forall _ _) (dut_isu_operand_view_equations choices phase previous inputs states view) (@Snode VarOrder.T (46135%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46137%num)) (@Eref VarOrder.T (46136%num))))).
 cbn[dut_isu_operand_statements List.In];tauto. }
 have LT : TE.vtyp (46137%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 { apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto. }
 have RT : TE.vtyp (46136%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 { apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto. }
 exact (proj2 (operand_or_node choices phase [::] _ _ (46135%num) (46137%num) (46136%num) E LT RT)).
Qed.
Print Assumptions or_46135_in_view.
Theorem or_46011_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (46011%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 DAC.fit (Fuint 64) (orB (Store.acc (46135%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) (Store.acc (46134%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))).
Proof.
 have E : firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (46011%num)
 (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46135%num)) (@Eref VarOrder.T (46134%num))).
 { apply (proj1 (List.Forall_forall _ _) (dut_isu_operand_view_equations choices phase previous inputs states view) (@Snode VarOrder.T (46011%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46135%num)) (@Eref VarOrder.T (46134%num))))).
 cbn[dut_isu_operand_statements List.In];tauto. }
 have LT : TE.vtyp (46135%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 { apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto. }
 have RT : TE.vtyp (46134%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 { apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto. }
 exact (proj2 (operand_or_node choices phase [::] _ _ (46011%num) (46135%num) (46134%num) E LT RT)).
Qed.
Print Assumptions or_46011_in_view.
Theorem or_46087_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (46087%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 DAC.fit (Fuint 64) (orB (Store.acc (46089%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) (Store.acc (46088%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))).
Proof.
 have E : firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (46087%num)
 (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46089%num)) (@Eref VarOrder.T (46088%num))).
 { apply (proj1 (List.Forall_forall _ _) (dut_isu_operand_view_equations choices phase previous inputs states view) (@Snode VarOrder.T (46087%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46089%num)) (@Eref VarOrder.T (46088%num))))).
 cbn[dut_isu_operand_statements List.In];tauto. }
 have LT : TE.vtyp (46089%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 { apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto. }
 have RT : TE.vtyp (46088%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 { apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto. }
 exact (proj2 (operand_or_node choices phase [::] _ _ (46087%num) (46089%num) (46088%num) E LT RT)).
Qed.
Print Assumptions or_46087_in_view.
Theorem or_46085_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (46085%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 DAC.fit (Fuint 64) (orB (Store.acc (46087%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) (Store.acc (46086%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))).
Proof.
 have E : firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (46085%num)
 (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46087%num)) (@Eref VarOrder.T (46086%num))).
 { apply (proj1 (List.Forall_forall _ _) (dut_isu_operand_view_equations choices phase previous inputs states view) (@Snode VarOrder.T (46085%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46087%num)) (@Eref VarOrder.T (46086%num))))).
 cbn[dut_isu_operand_statements List.In];tauto. }
 have LT : TE.vtyp (46087%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 { apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto. }
 have RT : TE.vtyp (46086%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 { apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto. }
 exact (proj2 (operand_or_node choices phase [::] _ _ (46085%num) (46087%num) (46086%num) E LT RT)).
Qed.
Print Assumptions or_46085_in_view.
Theorem or_46010_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (46010%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 DAC.fit (Fuint 64) (orB (Store.acc (46085%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) (Store.acc (46084%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))).
Proof.
 have E : firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (46010%num)
 (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46085%num)) (@Eref VarOrder.T (46084%num))).
 { apply (proj1 (List.Forall_forall _ _) (dut_isu_operand_view_equations choices phase previous inputs states view) (@Snode VarOrder.T (46010%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46085%num)) (@Eref VarOrder.T (46084%num))))).
 cbn[dut_isu_operand_statements List.In];tauto. }
 have LT : TE.vtyp (46085%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 { apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto. }
 have RT : TE.vtyp (46084%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 { apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto. }
 exact (proj2 (operand_or_node choices phase [::] _ _ (46010%num) (46085%num) (46084%num) E LT RT)).
Qed.
Print Assumptions or_46010_in_view.
