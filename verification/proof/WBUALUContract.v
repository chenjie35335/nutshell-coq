From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone WBUALUSelection WBUALUEvaluation WBUALUNodes WBUALUTypes WBUALUConnections WBUALUWireFacts.
Theorem wbu_alu_successful_evaluation choices phase previous sample resetting states :
 OX_R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 exists state, OX_C.state_at [::] states = Some state /\
 (Store.acc (7879%num) (OX_C.current_values state) = from_nat 3 0 ->
 Store.acc (8025%num) (OX_C.current_values state) =
 DAC.fit (Fuint 64) (Store.acc (7452%num) (OX_C.current_values state))).
Proof.
 move=> Run.
 have [state [types [Root [Nodes [Types Connections]]]]] :=
 wbu_alu_evaluation_snapshot choices phase previous sample resetting states Run.
 exists state. split; first exact Root. move=> Selected.
 have T7879 : TE.vtyp (7879%num) types = Fuint 3.
 { apply Types. unfold wbu_alu_runtime_wires; repeat (first [left; reflexivity | right]). }
 have T7863 : TE.vtyp (7863%num) types = Fuint 64.
 { apply Types. unfold wbu_alu_runtime_wires; repeat (first [left; reflexivity | right]). }
 have T7862 : TE.vtyp (7862%num) types = Fuint 64.
 { apply Types. unfold wbu_alu_runtime_wires; repeat (first [left; reflexivity | right]). }
 have T7861 : TE.vtyp (7861%num) types = Fuint 64.
 { apply Types. unfold wbu_alu_runtime_wires; repeat (first [left; reflexivity | right]). }
 have T7860 : TE.vtyp (7860%num) types = Fuint 64.
 { apply Types. unfold wbu_alu_runtime_wires; repeat (first [left; reflexivity | right]). }
 have T7859 : TE.vtyp (7859%num) types = Fuint 64.
 { apply Types. unfold wbu_alu_runtime_wires; repeat (first [left; reflexivity | right]). }
 have T8024 : TE.vtyp (8024%num) types = Fuint 64.
 { apply Types. unfold wbu_alu_runtime_wires; repeat (first [left; reflexivity | right]). }
 have T8025 : TE.vtyp (8025%num) types = Fuint 64.
 { apply Types. unfold wbu_alu_runtime_wires; repeat (first [left; reflexivity | right]). }
 have T7452 : TE.vtyp (7452%num) types = Fuint 64.
 { apply Types. unfold wbu_alu_runtime_wires; repeat (first [left; reflexivity | right]). }
 have E0 : dut_add64_node_equation choices phase [::] types (OX_C.current_values state) lo_module_0_stmt_55734.
 { apply (proj1 (List.Forall_forall _ _) Nodes).
   unfold wbu_alu_selection_statements; repeat (first [left; reflexivity | right]). }
 have E1 : dut_add64_node_equation choices phase [::] types (OX_C.current_values state) lo_module_0_stmt_55735.
 { apply (proj1 (List.Forall_forall _ _) Nodes).
   unfold wbu_alu_selection_statements; repeat (first [left; reflexivity | right]). }
 have E2 : dut_add64_node_equation choices phase [::] types (OX_C.current_values state) lo_module_0_stmt_55736.
 { apply (proj1 (List.Forall_forall _ _) Nodes).
   unfold wbu_alu_selection_statements; repeat (first [left; reflexivity | right]). }
 have E3 : dut_add64_node_equation choices phase [::] types (OX_C.current_values state) lo_module_0_stmt_55737.
 { apply (proj1 (List.Forall_forall _ _) Nodes).
   unfold wbu_alu_selection_statements; repeat (first [left; reflexivity | right]). }
 have E4 : dut_add64_node_equation choices phase [::] types (OX_C.current_values state) lo_module_0_stmt_55738.
 { apply (proj1 (List.Forall_forall _ _) Nodes).
   unfold wbu_alu_selection_statements; repeat (first [left; reflexivity | right]). }
 have E5 : dut_add64_node_equation choices phase [::] types (OX_C.current_values state) lo_module_0_stmt_55756.
 { apply (proj1 (List.Forall_forall _ _) Nodes).
   unfold wbu_alu_selection_statements; repeat (first [left; reflexivity | right]). }
 have T0 := proj1 E0. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T0. rewrite T7863 in T0.
 have T1 := proj1 E1. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T1. rewrite T7862 T0 in T1.
 have T2 := proj1 E2. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T2. rewrite T7861 T1 in T2.
 have T3 := proj1 E3. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T3. rewrite T7860 T2 in T3.
 have T4 := proj1 E4. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T4. rewrite T7859 T3 in T4.
 have SelectedLane := wbu_alu_selected_lane choices phase [::] types (OX_C.current_values state) T7879 T7863 T7862 T7861 T7860 T7859 E0 E1 E2 E3 E4 Selected.
 have OutputNode := wbu_uint64_node_ref choices phase [::] types (OX_C.current_values state) (8610%num) (8612%num) E5 T4.
 have C8024 : OX_X.final_connection_equation choices phase [::] types (OX_C.current_values state) (8024%num) (@Eref VarOrder.T (8610%num)).
 { apply Connections. unfold wbu_alu_connections; repeat (first [left; reflexivity | right]). }
 have V8024 := wbu_uint64_connection choices phase [::] types (OX_C.current_values state) (8024%num) (8610%num) C8024 T8024.
 have C8025 : OX_X.final_connection_equation choices phase [::] types (OX_C.current_values state) (8025%num) (@Eref VarOrder.T (8024%num)).
 { apply Connections. unfold wbu_alu_connections; repeat (first [left; reflexivity | right]). }
 have V8025 := wbu_uint64_connection choices phase [::] types (OX_C.current_values state) (8025%num) (8024%num) C8025 T8025.
 have C7863 : OX_X.final_connection_equation choices phase [::] types (OX_C.current_values state) (7863%num) (@Eref VarOrder.T (7452%num)).
 { apply Connections. unfold wbu_alu_connections; repeat (first [left; reflexivity | right]). }
 have V7863 := wbu_uint64_connection choices phase [::] types (OX_C.current_values state) (7863%num) (7452%num) C7863 T7863.
 rewrite V8025 V8024 OutputNode SelectedLane V7863 !wbu_fit64_idempotent. reflexivity.
Qed.
Print Assumptions wbu_alu_successful_evaluation.
