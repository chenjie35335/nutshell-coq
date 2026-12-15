From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTIssueOperandBindings DUTIssueOperandTypes DUTIssueOperandContract DUTIssueInstructionHold.
Module DUTIssueOperandHold.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Lemma hold_left {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc (7574%num)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (7574%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegType : TE.vtyp (7574%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 {apply NutProof.DUTIssueOperandContract.DUTIssueOperandContract.operand_type. cbn[issue_operand_type_frontier List.In];tauto. }
 have SourceType : TE.vtyp (8326%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 {apply NutProof.DUTIssueOperandContract.DUTIssueOperandContract.operand_type. cbn[issue_operand_type_frontier List.In];tauto. }
 have Node : List.In(@Snode VarOrder.T (7573%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8326%num))(@Eref VarOrder.T (7574%num))))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.control_equation_pending. cbn[NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.control_equation_statements List.In];tauto. }
 exact(NutProof.DUTIssueInstructionHold.DUTIssueInstructionHold.lane_disabled_hold view (7574%num) 64 (1298%num) (7573%num) (8324%num) (8326%num)
 NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.left_decl_prefix NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.left_decl_suffix NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.left_drive_prefix NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.left_drive_suffix NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.left_decl_split NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.left_drive_split NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.left_reg_member NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.left_decl_before NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.left_decl_after NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.left_drive_after Node RegType SourceType Enable).
Qed.
Theorem issue_left_hold_two_views choices first_phase phase older first_inputs middle inputs states
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc (7574%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (7574%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=> Enable.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7574%num) 64 (1298%num) NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.left_decl_prefix NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.left_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before) NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.left_decl_split NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.left_decl_after NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.left_pending_frame.
 by rewrite Carry (hold_left before Enable).
Qed.
Print Assumptions issue_left_hold_two_views.
Theorem issue_left_transition_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc (7574%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)=
 (if is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))
 then firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (7574%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))
 else firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (8326%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
Proof.
 case Capture:(is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
 - exact (issue_left_hold_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture).
 - exact (NutProof.DUTIssueOperandContract.DUTIssueOperandContract.issue_left_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture).
Qed.
Print Assumptions issue_left_transition_two_views.
Lemma hold_right {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc (7572%num)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (7572%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegType : TE.vtyp (7572%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 {apply NutProof.DUTIssueOperandContract.DUTIssueOperandContract.operand_type. cbn[issue_operand_type_frontier List.In];tauto. }
 have SourceType : TE.vtyp (8325%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 {apply NutProof.DUTIssueOperandContract.DUTIssueOperandContract.operand_type. cbn[issue_operand_type_frontier List.In];tauto. }
 have Node : List.In(@Snode VarOrder.T (7571%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8325%num))(@Eref VarOrder.T (7572%num))))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.control_equation_pending. cbn[NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.control_equation_statements List.In];tauto. }
 exact(NutProof.DUTIssueInstructionHold.DUTIssueInstructionHold.lane_disabled_hold view (7572%num) 64 (1298%num) (7571%num) (8324%num) (8325%num)
 NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.right_decl_prefix NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.right_decl_suffix NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.right_drive_prefix NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.right_drive_suffix NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.right_decl_split NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.right_drive_split NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.right_reg_member NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.right_decl_before NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.right_decl_after NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.right_drive_after Node RegType SourceType Enable).
Qed.
Theorem issue_right_hold_two_views choices first_phase phase older first_inputs middle inputs states
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc (7572%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (7572%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=> Enable.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7572%num) 64 (1298%num) NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.right_decl_prefix NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.right_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before) NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.right_decl_split NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.right_decl_after NutProof.DUTIssueOperandBindings.DUTIssueOperandBindings.right_pending_frame.
 by rewrite Carry (hold_right before Enable).
Qed.
Print Assumptions issue_right_hold_two_views.
Theorem issue_right_transition_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc (7572%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)=
 (if is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))
 then firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (7572%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))
 else firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (8325%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
Proof.
 case Capture:(is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
 - exact (issue_right_hold_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture).
 - exact (NutProof.DUTIssueOperandContract.DUTIssueOperandContract.issue_right_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture).
Qed.
Print Assumptions issue_right_transition_two_views.
End DUTIssueOperandHold.
