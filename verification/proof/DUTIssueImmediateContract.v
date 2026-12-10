From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTIssueImmediateBindings DUTIssueImmediateTypes DUTIssueInstructionHold.
Module DUTIssueImmediateContract.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=DUTIssueImmediateBindings.DUTIssueImmediateBindings.
Module C:=LoCircuit.LoCircuit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma operand_type {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) id :
 List.In(id,Fuint 64)DUTIssueImmediateTypes.DUTIssueImmediateTypes.wires -> TE.vtyp id(V.view_types view)=Fuint 64.
Proof. move=> Member. exact(DUTIssueImmediateTypes.DUTIssueImmediateTypes.wire_type choices phase previous inputs states view _ _ Member). Qed.
Lemma capture_immediate {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store view))=false ->
 Store.acc (7570%num)(C.next_registers(V.view_state view))=C.fit(Fuint 64)(Store.acc (8323%num)(L.lane_store view)).
Proof.
 move=> Enable.
 have RegType : TE.vtyp (7570%num)(V.view_types view)=Fuint 64.
 {apply operand_type. cbn[DUTIssueImmediateTypes.DUTIssueImmediateTypes.wires List.In];tauto. }
 have SourceType : TE.vtyp (8323%num)(V.view_types view)=Fuint 64.
 {apply operand_type. cbn[DUTIssueImmediateTypes.DUTIssueImmediateTypes.wires List.In];tauto. }
 have Node : List.In(@Snode VarOrder.T (7569%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8323%num))(@Eref VarOrder.T (7570%num))))(C.pending lo_module_0_stmts).
 {apply B.control_equation_pending. cbn[B.control_equation_statements List.In];tauto. }
 exact(L.lane_enabled_capture view (7570%num) 64 (1298%num) (7569%num) (8324%num) (8323%num)
 B.immediate_decl_prefix B.immediate_decl_suffix B.immediate_drive_prefix B.immediate_drive_suffix B.immediate_decl_split B.immediate_drive_split B.immediate_reg_member B.immediate_decl_before B.immediate_decl_after B.immediate_drive_after Node RegType SourceType Enable).
Qed.
Theorem issue_immediate_two_views choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store before))=false ->
 Store.acc (7570%num)(L.lane_store after)=C.fit(Fuint 64)(Store.acc (8323%num)(L.lane_store before)).
Proof.
 move=> Enable.
 have Carry:=L.lane_current_carry after (7570%num) 64 (1298%num) B.immediate_decl_prefix B.immediate_decl_suffix (V.view_state before)(V.view_root before) B.immediate_decl_split B.immediate_decl_after B.immediate_pending_frame.
 by rewrite Carry (capture_immediate before Enable).
Qed.
Print Assumptions issue_immediate_two_views.
Module H:=DUTIssueInstructionHold.DUTIssueInstructionHold.
Lemma hold_immediate {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store view))=true ->
 Store.acc (7570%num)(C.next_registers(V.view_state view))=C.fit(Fuint 64)(Store.acc (7570%num)(L.lane_store view)).
Proof.
 move=> Enable.
 have RegType : TE.vtyp (7570%num)(V.view_types view)=Fuint 64.
 {apply operand_type. cbn[DUTIssueImmediateTypes.DUTIssueImmediateTypes.wires List.In];tauto. }
 have SourceType : TE.vtyp (8323%num)(V.view_types view)=Fuint 64.
 {apply operand_type. cbn[DUTIssueImmediateTypes.DUTIssueImmediateTypes.wires List.In];tauto. }
 have Node : List.In(@Snode VarOrder.T (7569%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8323%num))(@Eref VarOrder.T (7570%num))))(C.pending lo_module_0_stmts).
 {apply B.control_equation_pending. cbn[B.control_equation_statements List.In];tauto. }
 exact(H.lane_disabled_hold view (7570%num) 64 (1298%num) (7569%num) (8324%num) (8323%num)
 B.immediate_decl_prefix B.immediate_decl_suffix B.immediate_drive_prefix B.immediate_drive_suffix B.immediate_decl_split B.immediate_drive_split B.immediate_reg_member B.immediate_decl_before B.immediate_decl_after B.immediate_drive_after Node RegType SourceType Enable).
Qed.
Theorem issue_immediate_hold_two_views choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store before))=true ->
 Store.acc (7570%num)(L.lane_store after)=C.fit(Fuint 64)(Store.acc (7570%num)(L.lane_store before)).
Proof.
 move=> Enable.
 have Carry:=L.lane_current_carry after (7570%num) 64 (1298%num) B.immediate_decl_prefix B.immediate_decl_suffix (V.view_state before)(V.view_root before) B.immediate_decl_split B.immediate_decl_after B.immediate_pending_frame.
 by rewrite Carry (hold_immediate before Enable).
Qed.
Print Assumptions issue_immediate_hold_two_views.
Theorem issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0)(v1:V.edge_view choices p1 s0 i1 s1) :
 Store.acc (7570%num)(L.lane_store v1)=
 (if is_zero(Store.acc (8324%num)(L.lane_store v0))
 then C.fit(Fuint 64)(Store.acc (7570%num)(L.lane_store v0))
 else C.fit(Fuint 64)(Store.acc (8323%num)(L.lane_store v0))).
Proof.
 case Capture:(is_zero(Store.acc (8324%num)(L.lane_store v0))).
 - exact (issue_immediate_hold_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture).
 - exact (issue_immediate_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture).
Qed.
Print Assumptions issue_immediate_transition_two_views.
End DUTIssueImmediateContract.
