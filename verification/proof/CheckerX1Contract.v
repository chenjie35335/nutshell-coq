From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone
 CheckerX1Evaluation CheckerX1Nodes CheckerX1Types CheckerX1Connections WBUALUWireFacts.
Theorem checker_x1_successful_evaluation choices phase previous sample resetting states :
 OX_R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 exists state, OX_C.state_at [::] states = Some state /\
 Store.acc (8598%num) (OX_C.current_values state) =
 DAC.fit (Fuint 64) (Store.acc (45963%num) (OX_C.current_values state)).
Proof.
 move=> Run.
 have [state [types [Root [Nodes [Types Connections]]]]] :=
 checker_x1_evaluation_snapshot choices phase previous sample resetting states Run.
 have T45963 : TE.vtyp (45963%num) types = Fuint 64.
 { apply Types. unfold checker_x1_runtime_wires; repeat (first [left; reflexivity | right]). }
 have T8208 : TE.vtyp (8208%num) types = Fuint 64.
 { apply Types. unfold checker_x1_runtime_wires; repeat (first [left; reflexivity | right]). }
 have T7844 : TE.vtyp (7844%num) types = Fuint 64.
 { apply Types. unfold checker_x1_runtime_wires; repeat (first [left; reflexivity | right]). }
 have T8598 : TE.vtyp (8598%num) types = Fuint 64.
 { apply Types. unfold checker_x1_runtime_wires; repeat (first [left; reflexivity | right]). }
 have E46001 : dut_add64_node_equation choices phase [::] types (OX_C.current_values state) lo_module_0_stmt_16545.
 { apply (proj1 (List.Forall_forall _ _) Nodes).
   unfold checker_x1_statements; repeat (first [left; reflexivity | right]). }
 have V46001 := wbu_uint64_node_ref choices phase [::] types (OX_C.current_values state) (46001%num) (45963%num) E46001 T45963.
 have E7843 : dut_add64_node_equation choices phase [::] types (OX_C.current_values state) lo_module_0_stmt_56285.
 { apply (proj1 (List.Forall_forall _ _) Nodes).
   unfold checker_x1_statements; repeat (first [left; reflexivity | right]). }
 have V7843 := wbu_uint64_node_ref choices phase [::] types (OX_C.current_values state) (7843%num) (8208%num) E7843 T8208.
 have E8597 : dut_add64_node_equation choices phase [::] types (OX_C.current_values state) lo_module_0_stmt_55759.
 { apply (proj1 (List.Forall_forall _ _) Nodes).
   unfold checker_x1_statements; repeat (first [left; reflexivity | right]). }
 have V8597 := wbu_uint64_node_ref choices phase [::] types (OX_C.current_values state) (8597%num) (7844%num) E8597 T7844.
 have E8208 : OX_X.final_connection_equation choices phase [::] types (OX_C.current_values state) (8208%num) (@Eref VarOrder.T (46001%num)).
 { apply Connections. unfold checker_x1_connections; repeat (first [left; reflexivity | right]). }
 have V8208 := wbu_uint64_connection choices phase [::] types (OX_C.current_values state) (8208%num) (46001%num) E8208 T8208.
 have E7844 : OX_X.final_connection_equation choices phase [::] types (OX_C.current_values state) (7844%num) (@Eref VarOrder.T (7843%num)).
 { apply Connections. unfold checker_x1_connections; repeat (first [left; reflexivity | right]). }
 have V7844 := wbu_uint64_connection choices phase [::] types (OX_C.current_values state) (7844%num) (7843%num) E7844 T7844.
 have E8598 : OX_X.final_connection_equation choices phase [::] types (OX_C.current_values state) (8598%num) (@Eref VarOrder.T (8597%num)).
 { apply Connections. unfold checker_x1_connections; repeat (first [left; reflexivity | right]). }
 have V8598 := wbu_uint64_connection choices phase [::] types (OX_C.current_values state) (8598%num) (8597%num) E8598 T8598.
 exists state. split; first exact Root.
 rewrite V8598 V8597 V7844 V7843 V8208 V46001 !wbu_fit64_idempotent. reflexivity.
Qed.
Print Assumptions checker_x1_successful_evaluation.
