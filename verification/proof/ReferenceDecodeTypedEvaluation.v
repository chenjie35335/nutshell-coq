From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone
 ReferenceDecodeEvaluation ReferenceDecodeNodes ReferenceDecodeFrontier ReferenceInstructionType.
Theorem reference_decode_typed_evaluation choices phase previous sample resetting states :
 OX_R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 exists state types, OX_C.state_at [::] states = Some state /\
 reference_decode_equations choices phase types (OX_C.current_values state) /\
 TE.vtyp (14936%num) types = Fuint 32 /\ TE.vtyp (9772%num) types = Fuint 1.
Proof.
 move=> Run.
 have [state [types [Root [Nodes Types]]]] := reference_decode_evaluation_snapshot choices phase previous sample resetting states Run.
 have Input : TE.vtyp (9773%num) types = Fuint 32.
 { apply Types. unfold reference_decode_runtime_wires; by left. }
 have ValidType : TE.vtyp (9772%num) types = Fuint 1.
 { apply Types. unfold reference_decode_runtime_wires; by right; left. }
 have Node statement : List.In statement reference_decode_statements -> dut_add64_node_equation choices phase [::] types (OX_C.current_values state) statement.
 { exact (proj1 (List.Forall_forall _ _) Nodes statement). }
 have E0 : dut_add64_node_equation choices phase [::] types (OX_C.current_values state) lo_module_0_stmt_22947.
 { apply Node. unfold reference_decode_statements; repeat (first [left; reflexivity | right]). }
 have E1 : dut_add64_node_equation choices phase [::] types (OX_C.current_values state) lo_module_0_stmt_22948.
 { apply Node. unfold reference_decode_statements; repeat (first [left; reflexivity | right]). }
 have E2 : dut_add64_node_equation choices phase [::] types (OX_C.current_values state) lo_module_0_stmt_22949.
 { apply Node. unfold reference_decode_statements; repeat (first [left; reflexivity | right]). }
 exists state,types. split; first exact Root. split; first exact Nodes.
 split; [exact (reference_instruction_type choices phase [::] types (OX_C.current_values state) Input E0 E1 E2)|exact ValidType].
Qed.
Print Assumptions reference_decode_typed_evaluation.
