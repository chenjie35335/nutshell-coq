From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone DUTAdd64Membership ActualFlatEdgeView DUTOperandInputTypes LoInputKeys.
Definition dut_operand_connections : seq OX_C.stmt :=
 [::lo_module_0_stmt_21897;lo_module_0_stmt_21898;lo_module_0_stmt_56527;lo_module_0_stmt_56528;lo_module_0_stmt_21629;lo_module_0_stmt_21630].
Definition dut_operand_connection_positions : seq nat := [::21897;21898;56527;56528;21629;21630].
Lemma dut_operand_connection_slice :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) dut_operand_connection_positions = dut_operand_connections.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_operand_connection_bounds : all (fun i => i < size lo_module_0_stmts) dut_operand_connection_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_operand_connection_filter : all x0_pending_filter dut_operand_connections = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids.
Lemma dut_operand_connection_member st : List.In st dut_operand_connections -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- dut_operand_connection_slice. apply selected_nth_member. intros i Member.
 exact (OX_N.all_list_member _ _ _ _ dut_operand_connection_bounds Member).
Qed.
Lemma dut_operand_connection_pending st : List.In st dut_operand_connections -> List.In st (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold OX_C.pending. apply List.filter_In. split; first exact (dut_operand_connection_member _ Member).
 exact (OX_N.all_list_member _ _ _ _ dut_operand_connection_filter Member).
Qed.
Print Assumptions dut_operand_connection_pending.


Lemma operand_type choices phase previous sample states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) identifier : List.In (identifier,Fuint 64) dut_operand_input_runtime_wires ->
 TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
Proof. move=> Member.
   have Initial := OX_N.all_list_member _ _ _ _ dut_operand_input_runtime_initial_types Member.
   have Outside := OX_N.all_list_member _ _ _ _ dut_operand_input_runtime_outside_pending Member.
   cbn [OX_T.wire_initial_check] in Initial. move/eqP: Initial => Initial.
   have Frame : TE.find identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = TE.find identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.type_env lo_module_0_ports lo_module_0_stmts).
   { eapply OX_X.x0_settle_type_frame; [exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_settle view)|exact Outside]. }
   have Converted := type_find_congruence identifier _ _ Frame.
   by rewrite Converted Initial. Qed.
Theorem dut_operand_41619_from_register choices phase previous sample states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 Store.acc (41619%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 DAC.fit (Fuint 64) (DAC.fit (Fuint 64) (extract 63 0
 (DAC.fit (Fuint 64) (Store.acc (7574%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))))).
Proof.
 have Typ identifier : List.In (identifier,Fuint 64) dut_operand_input_runtime_wires -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 := operand_type choices phase previous sample states view identifier.
 have P st : List.In st dut_operand_connections -> List.In st (OX_C.pending lo_module_0_stmts) := dut_operand_connection_pending st.
 have Mwire : List.In lo_module_0_stmt_56527 dut_operand_connections by cbn[dut_operand_connections List.In];tauto.
 have Mnode : List.In lo_module_0_stmt_21629 dut_operand_connections by cbn[dut_operand_connections List.In];tauto.
 have Mconn : List.In lo_module_0_stmt_21897 dut_operand_connections by cbn[dut_operand_connections List.In];tauto.
 have [word [Eval Wire]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (7956%num) (@Eref VarOrder.T (7574%num)) (P _ Mwire).
 change (Some (Store.acc (7574%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=Some word) in Eval.
 have Eq := Some_inj Eval. subst word.
 have Tsrc : TE.vtyp (7956%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by apply Typ;cbn[dut_operand_input_runtime_wires List.In];tauto.
 rewrite Tsrc in Wire.
 have Node := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41415%num) (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (7956%num))) (P _ Mnode).
 have [NT NV] := dut_add64_node_legacy_value _ _ _ _ _ _ _ Node (Logic.eq_refl true).
 change (Store.acc (41415%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=DAC.fit (Fuint 64) (extract 63 0 (Store.acc (7956%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in NV.
 have [out [EvalOut Out]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (41619%num) (@Eref VarOrder.T (41415%num)) (P _ Mconn).
 change (Some (Store.acc (41415%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=Some out) in EvalOut.
 have EqOut := Some_inj EvalOut. subst out.
 have Tsink : TE.vtyp (41619%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by apply Typ;cbn[dut_operand_input_runtime_wires List.In];tauto.
 by rewrite Out Tsink NV Wire.
Qed.
Print Assumptions dut_operand_41619_from_register.
Theorem dut_operand_41618_from_register choices phase previous sample states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 Store.acc (41618%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 DAC.fit (Fuint 64) (DAC.fit (Fuint 64) (extract 63 0
 (DAC.fit (Fuint 64) (Store.acc (7572%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))))).
Proof.
 have Typ identifier : List.In (identifier,Fuint 64) dut_operand_input_runtime_wires -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 := operand_type choices phase previous sample states view identifier.
 have P st : List.In st dut_operand_connections -> List.In st (OX_C.pending lo_module_0_stmts) := dut_operand_connection_pending st.
 have Mwire : List.In lo_module_0_stmt_56528 dut_operand_connections by cbn[dut_operand_connections List.In];tauto.
 have Mnode : List.In lo_module_0_stmt_21630 dut_operand_connections by cbn[dut_operand_connections List.In];tauto.
 have Mconn : List.In lo_module_0_stmt_21898 dut_operand_connections by cbn[dut_operand_connections List.In];tauto.
 have [word [Eval Wire]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (7955%num) (@Eref VarOrder.T (7572%num)) (P _ Mwire).
 change (Some (Store.acc (7572%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=Some word) in Eval.
 have Eq := Some_inj Eval. subst word.
 have Tsrc : TE.vtyp (7955%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by apply Typ;cbn[dut_operand_input_runtime_wires List.In];tauto.
 rewrite Tsrc in Wire.
 have Node := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41413%num) (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (7955%num))) (P _ Mnode).
 have [NT NV] := dut_add64_node_legacy_value _ _ _ _ _ _ _ Node (Logic.eq_refl true).
 change (Store.acc (41413%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=DAC.fit (Fuint 64) (extract 63 0 (Store.acc (7955%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in NV.
 have [out [EvalOut Out]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (41618%num) (@Eref VarOrder.T (41413%num)) (P _ Mconn).
 change (Some (Store.acc (41413%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=Some out) in EvalOut.
 have EqOut := Some_inj EvalOut. subst out.
 have Tsink : TE.vtyp (41618%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by apply Typ;cbn[dut_operand_input_runtime_wires List.In];tauto.
 by rewrite Out Tsink NV Wire.
Qed.
Print Assumptions dut_operand_41618_from_register.
