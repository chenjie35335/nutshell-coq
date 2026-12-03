From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion OriginalALUAssertion LoInputKeys
 DUTAdd64Cone ActualFlatEdgeView ReferenceDecodeNodes ReferenceDecodeView
 ReferenceDecodeFrontier ReferenceInstructionType.
Module VT := ActualFlatEdgeView.ActualFlatEdgeView.
Local Opaque lo_module_0_stmts VT.C.pending VT.C.reg_ids TE.vtyp.
Theorem reference_decode_view_wire_types choices phase previous sample states
 (view : VT.edge_view choices phase previous sample states) identifier typ :
 List.In (identifier,typ) reference_decode_runtime_wires ->
 TE.vtyp identifier (@VT.view_types choices phase previous sample states view) = typ.
Proof.
 move=> Member.
 have Initial := OX_N.all_list_member _ _ _ _ reference_decode_runtime_initial_types Member.
 have Outside := OX_N.all_list_member _ _ _ _ reference_decode_runtime_outside_pending Member.
 cbn [OX_T.wire_initial_check] in Initial. move/eqP: Initial => Initial.
 have Frame : TE.find identifier (@VT.view_types choices phase previous sample states view) =
 TE.find identifier (VT.C.type_env lo_module_0_ports lo_module_0_stmts).
 { eapply OX_X.x0_settle_type_frame; [exact (VT.view_settle view)|exact Outside]. }
 have Converted := type_find_congruence identifier _ _ Frame.
 by rewrite Converted Initial.
Qed.
Theorem reference_decode_view_instruction_type choices phase previous sample states
 (view : VT.edge_view choices phase previous sample states) :
 TE.vtyp (14936%num) (@VT.view_types choices phase previous sample states view) = Fuint 32.
Proof.
 have Nodes := reference_decode_view_equations choices phase previous sample states view.
 have Input : TE.vtyp (9773%num) (@VT.view_types choices phase previous sample states view) = Fuint 32.
 { apply (reference_decode_view_wire_types choices phase previous sample states view).
   unfold reference_decode_runtime_wires; by left. }
 have Node statement : List.In statement reference_decode_statements ->
 dut_add64_node_equation choices phase [::]
 (@VT.view_types choices phase previous sample states view)
 (VT.C.current_values (@VT.view_state choices phase previous sample states view)) statement.
 { exact (proj1 (List.Forall_forall _ _) Nodes statement). }
 apply (reference_instruction_type choices phase [::]
 (@VT.view_types choices phase previous sample states view)
 (VT.C.current_values (@VT.view_state choices phase previous sample states view)) Input).
 all: apply Node; unfold reference_decode_statements; repeat (first [left; reflexivity | right]).
Qed.
Print Assumptions reference_decode_view_wire_types.
Print Assumptions reference_decode_view_instruction_type.
