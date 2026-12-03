From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTIssueOperandBindings DUTIssueOperandTypes DUTIssueOperandContract DUTIssueInstructionHold.
Module DUTIssueOperandHold.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=DUTIssueOperandBindings.DUTIssueOperandBindings.
Module C:=LoCircuit.LoCircuit.
Module K:=DUTIssueOperandContract.DUTIssueOperandContract.
Module H:=DUTIssueInstructionHold.DUTIssueInstructionHold.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma hold_left {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store view))=true ->
 Store.acc (7574%num)(C.next_registers(V.view_state view))=C.fit(Fuint 64)(Store.acc (7574%num)(L.lane_store view)).
Proof.
 move=> Enable.
 have RegType : TE.vtyp (7574%num)(V.view_types view)=Fuint 64.
 {apply K.operand_type. cbn[issue_operand_type_frontier List.In];tauto. }
 have SourceType : TE.vtyp (8326%num)(V.view_types view)=Fuint 64.
 {apply K.operand_type. cbn[issue_operand_type_frontier List.In];tauto. }
 have Node : List.In(@Snode VarOrder.T (7573%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8326%num))(@Eref VarOrder.T (7574%num))))(C.pending lo_module_0_stmts).
 {apply B.control_equation_pending. cbn[B.control_equation_statements List.In];tauto. }
 exact(H.lane_disabled_hold view (7574%num) 64 (1298%num) (7573%num) (8324%num) (8326%num)
 B.left_decl_prefix B.left_decl_suffix B.left_drive_prefix B.left_drive_suffix B.left_decl_split B.left_drive_split B.left_reg_member B.left_decl_before B.left_decl_after B.left_drive_after Node RegType SourceType Enable).
Qed.
Theorem issue_left_hold_two_views choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store before))=true ->
 Store.acc (7574%num)(L.lane_store after)=C.fit(Fuint 64)(Store.acc (7574%num)(L.lane_store before)).
Proof.
 move=> Enable.
 have Carry:=L.lane_current_carry after (7574%num) 64 (1298%num) B.left_decl_prefix B.left_decl_suffix (V.view_state before)(V.view_root before) B.left_decl_split B.left_decl_after B.left_pending_frame.
 by rewrite Carry (hold_left before Enable).
Qed.
Print Assumptions issue_left_hold_two_views.
Theorem issue_left_transition_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0)(v1:V.edge_view choices p1 s0 i1 s1) :
 Store.acc (7574%num)(L.lane_store v1)=
 (if is_zero(Store.acc (8324%num)(L.lane_store v0))
 then C.fit(Fuint 64)(Store.acc (7574%num)(L.lane_store v0))
 else C.fit(Fuint 64)(Store.acc (8326%num)(L.lane_store v0))).
Proof.
 case Capture:(is_zero(Store.acc (8324%num)(L.lane_store v0))).
 - exact (issue_left_hold_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture).
 - exact (K.issue_left_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture).
Qed.
Print Assumptions issue_left_transition_two_views.
Lemma hold_right {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store view))=true ->
 Store.acc (7572%num)(C.next_registers(V.view_state view))=C.fit(Fuint 64)(Store.acc (7572%num)(L.lane_store view)).
Proof.
 move=> Enable.
 have RegType : TE.vtyp (7572%num)(V.view_types view)=Fuint 64.
 {apply K.operand_type. cbn[issue_operand_type_frontier List.In];tauto. }
 have SourceType : TE.vtyp (8325%num)(V.view_types view)=Fuint 64.
 {apply K.operand_type. cbn[issue_operand_type_frontier List.In];tauto. }
 have Node : List.In(@Snode VarOrder.T (7571%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8325%num))(@Eref VarOrder.T (7572%num))))(C.pending lo_module_0_stmts).
 {apply B.control_equation_pending. cbn[B.control_equation_statements List.In];tauto. }
 exact(H.lane_disabled_hold view (7572%num) 64 (1298%num) (7571%num) (8324%num) (8325%num)
 B.right_decl_prefix B.right_decl_suffix B.right_drive_prefix B.right_drive_suffix B.right_decl_split B.right_drive_split B.right_reg_member B.right_decl_before B.right_decl_after B.right_drive_after Node RegType SourceType Enable).
Qed.
Theorem issue_right_hold_two_views choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store before))=true ->
 Store.acc (7572%num)(L.lane_store after)=C.fit(Fuint 64)(Store.acc (7572%num)(L.lane_store before)).
Proof.
 move=> Enable.
 have Carry:=L.lane_current_carry after (7572%num) 64 (1298%num) B.right_decl_prefix B.right_decl_suffix (V.view_state before)(V.view_root before) B.right_decl_split B.right_decl_after B.right_pending_frame.
 by rewrite Carry (hold_right before Enable).
Qed.
Print Assumptions issue_right_hold_two_views.
Theorem issue_right_transition_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0)(v1:V.edge_view choices p1 s0 i1 s1) :
 Store.acc (7572%num)(L.lane_store v1)=
 (if is_zero(Store.acc (8324%num)(L.lane_store v0))
 then C.fit(Fuint 64)(Store.acc (7572%num)(L.lane_store v0))
 else C.fit(Fuint 64)(Store.acc (8325%num)(L.lane_store v0))).
Proof.
 case Capture:(is_zero(Store.acc (8324%num)(L.lane_store v0))).
 - exact (issue_right_hold_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture).
 - exact (K.issue_right_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture).
Qed.
Print Assumptions issue_right_transition_two_views.
End DUTIssueOperandHold.
