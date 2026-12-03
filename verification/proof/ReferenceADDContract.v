From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone LoTypedNodeWidth
 ReferenceADDArithmetic ReferenceADDNodes ReferenceADDFrontier ReferenceADDOperandTypes
 ReferenceADDTypeMembership ReferenceADDEvaluation.
Theorem reference_add_successful_evaluation choices phase previous sample resetting states :
 OX_R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 exists state, OX_C.state_at [::] states = Some state /\
 to_Zpos (Store.acc (33903%num) (OX_C.current_values state)) =
 ((to_Zpos (Store.acc (33906%num) (OX_C.current_values state)) +
 to_Zpos (Store.acc (33905%num) (OX_C.current_values state))) mod 2 ^ 64)%Z.
Proof.
 move=> Run.
 have [state [types [Root [Nodes Types]]]] := reference_add_evaluation_snapshot choices phase previous sample resetting states Run.
 have Frontier identifier : List.In identifier reference_add_type_frontier -> TE.vtyp identifier types = Fuint 64.
 { move=> Member. apply Types.
   change (List.In (identifier,Fuint 64) (List.map (fun i => (i,Fuint 64)) reference_add_type_frontier)).
   exact (List.in_map (fun i => (i,Fuint 64)) _ _ Member). }
 have TypeEquations : List.Forall (dut_add64_node_equation choices phase [::] types (OX_C.current_values state)) reference_add_type_statements.
 { apply List.Forall_forall. move=> statement Member.
   apply (proj1 (List.Forall_forall _ _) Nodes). exact (reference_add_type_in_nodes _ Member). }
 have [LeftType RightType] := reference_add_operand_types choices phase [::] types (OX_C.current_values state) Frontier TypeEquations.
 have Node statement : List.In statement reference_add_statements -> dut_add64_node_equation choices phase [::] types (OX_C.current_values state) statement.
 { exact (proj1 (List.Forall_forall _ _) Nodes statement). }
 have ELeft : dut_add64_node_equation choices phase [::] types (OX_C.current_values state) lo_module_0_stmt_31248.
 { apply Node. unfold reference_add_statements; repeat (first [left; reflexivity | right]). }
 have ERight : dut_add64_node_equation choices phase [::] types (OX_C.current_values state) lo_module_0_stmt_31249.
 { apply Node. unfold reference_add_statements; repeat (first [left; reflexivity | right]). }
 have EAdd : dut_add64_node_equation choices phase [::] types (OX_C.current_values state) lo_module_0_stmt_31250.
 { apply Node. unfold reference_add_statements; repeat (first [left; reflexivity | right]). }
 have ETail : dut_add64_node_equation choices phase [::] types (OX_C.current_values state) lo_module_0_stmt_31251.
 { apply Node. unfold reference_add_statements; repeat (first [left; reflexivity | right]). }
 have LeftSize := typed_node_value_width choices phase [::] types (OX_C.current_values state) _ _ _ ELeft LeftType.
 have RightSize := typed_node_value_width choices phase [::] types (OX_C.current_values state) _ _ _ ERight RightType.
 exists state. split; first exact Root.
 exact (reference_add_arithmetic choices phase [::] types (OX_C.current_values state) EAdd ETail LeftType RightType LeftSize RightSize).
Qed.
Print Assumptions reference_add_successful_evaluation.
