From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone DUTAdd64Membership ActualFlatEdgeView DUTIssueOperandTypes DUTOperandPayloadTypes DUTISUOperandNodes DUTISUOperandView ALUWritebackPipelineContracts LoInputKeys.
Definition isu_operand_output_connections : seq OX_C.stmt :=
 [::lo_module_0_stmt_16633;lo_module_0_stmt_16634].
Definition isu_operand_output_connection_positions : seq nat := [::16633;16634].
Lemma isu_operand_output_connection_slice :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) isu_operand_output_connection_positions = isu_operand_output_connections.
Proof. vm_compute. reflexivity. Qed.
Lemma isu_operand_output_connection_bounds : all (fun i => i < size lo_module_0_stmts) isu_operand_output_connection_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma isu_operand_output_connection_filter : all x0_pending_filter isu_operand_output_connections = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids.
Lemma isu_operand_output_connection_member st : List.In st isu_operand_output_connections -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- isu_operand_output_connection_slice. apply selected_nth_member. intros i Member.
 exact (OX_N.all_list_member _ _ _ _ isu_operand_output_connection_bounds Member).
Qed.
Lemma isu_operand_output_connection_pending st : List.In st isu_operand_output_connections -> List.In st (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold OX_C.pending. apply List.filter_In. split; first exact (isu_operand_output_connection_member _ Member).
 exact (OX_N.all_list_member _ _ _ _ isu_operand_output_connection_filter Member).
Qed.
Print Assumptions isu_operand_output_connection_pending.


Theorem isu_output_8326_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8326%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = DAC.fit (Fuint 64) (Store.acc (46011%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 have Tsrc : TE.vtyp (46011%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 { apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto. }
 have E : firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (46005%num) (@Eref VarOrder.T (46011%num)).
 { apply (proj1 (List.Forall_forall _ _) (dut_isu_operand_view_equations choices phase previous inputs states view) (@Snode VarOrder.T (46005%num) (@Eref VarOrder.T (46011%num)))).
 cbn[dut_isu_operand_statements List.In];tauto. }
 have [NT NV] := dut_add64_node_legacy_value _ _ _ _ _ _ _ E (Logic.eq_refl true).
 change (Store.acc (46005%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = DAC.fit (TE.vtyp (46011%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) (Store.acc (46011%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))) in NV.
 rewrite Tsrc in NV.
 have Tsink : TE.vtyp (8326%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 { apply (proj1 (List.Forall_forall _ _) (issue_operand_types_in_view choices phase previous inputs states view) (8326%num,Fuint 64)).
 cbn[issue_operand_type_frontier List.In];tauto. }
 have P : List.In lo_module_0_stmt_16633 (OX_C.pending lo_module_0_stmts).
 { apply isu_operand_output_connection_pending. cbn[isu_operand_output_connections List.In];tauto. }
 have [word [Eval Out]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (8326%num) (@Eref VarOrder.T (46005%num)) P.
 change (Some (Store.acc (46005%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=Some word) in Eval.
 have Eq := Some_inj Eval. subst word.
 rewrite Out Tsink NV. exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
Qed.
Print Assumptions isu_output_8326_in_view.
Theorem isu_output_8325_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8325%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = DAC.fit (Fuint 64) (Store.acc (46010%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 have Tsrc : TE.vtyp (46010%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 { apply operand_payload_types_in_view. cbn[operand_payload_targets List.In];tauto. }
 have E : firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (46004%num) (@Eref VarOrder.T (46010%num)).
 { apply (proj1 (List.Forall_forall _ _) (dut_isu_operand_view_equations choices phase previous inputs states view) (@Snode VarOrder.T (46004%num) (@Eref VarOrder.T (46010%num)))).
 cbn[dut_isu_operand_statements List.In];tauto. }
 have [NT NV] := dut_add64_node_legacy_value _ _ _ _ _ _ _ E (Logic.eq_refl true).
 change (Store.acc (46004%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = DAC.fit (TE.vtyp (46010%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) (Store.acc (46010%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))) in NV.
 rewrite Tsrc in NV.
 have Tsink : TE.vtyp (8325%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 { apply (proj1 (List.Forall_forall _ _) (issue_operand_types_in_view choices phase previous inputs states view) (8325%num,Fuint 64)).
 cbn[issue_operand_type_frontier List.In];tauto. }
 have P : List.In lo_module_0_stmt_16634 (OX_C.pending lo_module_0_stmts).
 { apply isu_operand_output_connection_pending. cbn[isu_operand_output_connections List.In];tauto. }
 have [word [Eval Out]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (8325%num) (@Eref VarOrder.T (46004%num)) P.
 change (Some (Store.acc (46004%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=Some word) in Eval.
 have Eq := Some_inj Eval. subst word.
 rewrite Out Tsink NV. exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
Qed.
Print Assumptions isu_output_8325_in_view.
