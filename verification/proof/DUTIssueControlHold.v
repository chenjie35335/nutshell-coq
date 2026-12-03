From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTIssueControlBindings DUTIssueControlTypes ALUWritebackPipelineContracts DUTIssueControlContract DUTIssueInstructionHold.
Module DUTIssueControlHold.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=DUTIssueControlBindings.DUTIssueControlBindings.
Module C:=LoCircuit.LoCircuit.
Module K:=DUTIssueControlContract.DUTIssueControlContract.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac imember := cbn[B.control_equation_statements List.In];tauto.
Ltac itype := apply K.issue_type;cbn[dut_issue_control_type_frontier List.In];tauto.
Lemma hold_func {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store view))=true ->
 Store.acc (7594%num)(C.next_registers(V.view_state view))=C.fit(Fuint 7)(Store.acc (7594%num)(L.lane_store view)).
Proof.
 move=> Enable.
 have RegisterType : TE.vtyp (7594%num)(V.view_types view)=Fuint 7 by itype.
 have SourceType : TE.vtyp (8336%num)(V.view_types view)=Fuint 7 by itype.
 have Node : List.In(@Snode VarOrder.T (7593%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8336%num))(@Eref VarOrder.T (7594%num))))(C.pending lo_module_0_stmts).
 {apply B.control_equation_pending. imember. }
 exact(DUTIssueInstructionHold.DUTIssueInstructionHold.lane_disabled_hold view (7594%num) 7 (1298%num) (7593%num) (8324%num) (8336%num)
 B.func_decl_prefix B.func_decl_suffix B.func_drive_prefix B.func_drive_suffix B.func_decl_split B.func_drive_split B.func_reg_member B.func_decl_before B.func_decl_after B.func_drive_after Node RegisterType SourceType Enable).
Qed.
Lemma hold_fu {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store view))=true ->
 Store.acc (7596%num)(C.next_registers(V.view_state view))=C.fit(Fuint 3)(Store.acc (7596%num)(L.lane_store view)).
Proof.
 move=> Enable.
 have RegisterType : TE.vtyp (7596%num)(V.view_types view)=Fuint 3 by itype.
 have SourceType : TE.vtyp (8337%num)(V.view_types view)=Fuint 3 by itype.
 have Node : List.In(@Snode VarOrder.T (7595%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8337%num))(@Eref VarOrder.T (7596%num))))(C.pending lo_module_0_stmts).
 {apply B.control_equation_pending. imember. }
 exact(DUTIssueInstructionHold.DUTIssueInstructionHold.lane_disabled_hold view (7596%num) 3 (1298%num) (7595%num) (8324%num) (8337%num)
 B.fu_decl_prefix B.fu_decl_suffix B.fu_drive_prefix B.fu_drive_suffix B.fu_decl_split B.fu_drive_split B.fu_reg_member B.fu_decl_before B.fu_decl_after B.fu_drive_after Node RegisterType SourceType Enable).
Qed.
Lemma hold_dest {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store view))=true ->
 Store.acc (7586%num)(C.next_registers(V.view_state view))=C.fit(Fuint 5)(Store.acc (7586%num)(L.lane_store view)).
Proof.
 move=> Enable.
 have RegisterType : TE.vtyp (7586%num)(V.view_types view)=Fuint 5 by itype.
 have SourceType : TE.vtyp (8332%num)(V.view_types view)=Fuint 5 by itype.
 have Node : List.In(@Snode VarOrder.T (7585%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8332%num))(@Eref VarOrder.T (7586%num))))(C.pending lo_module_0_stmts).
 {apply B.control_equation_pending. imember. }
 exact(DUTIssueInstructionHold.DUTIssueInstructionHold.lane_disabled_hold view (7586%num) 5 (1298%num) (7585%num) (8324%num) (8332%num)
 B.dest_decl_prefix B.dest_decl_suffix B.dest_drive_prefix B.dest_drive_suffix B.dest_decl_split B.dest_drive_split B.dest_reg_member B.dest_decl_before B.dest_decl_after B.dest_drive_after Node RegisterType SourceType Enable).
Qed.
Lemma hold_wen {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store view))=true ->
 Store.acc (7588%num)(C.next_registers(V.view_state view))=C.fit(Fuint 1)(Store.acc (7588%num)(L.lane_store view)).
Proof.
 move=> Enable.
 have RegisterType : TE.vtyp (7588%num)(V.view_types view)=Fuint 1 by itype.
 have SourceType : TE.vtyp (8333%num)(V.view_types view)=Fuint 1 by itype.
 have Node : List.In(@Snode VarOrder.T (7587%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8333%num))(@Eref VarOrder.T (7588%num))))(C.pending lo_module_0_stmts).
 {apply B.control_equation_pending. imember. }
 exact(DUTIssueInstructionHold.DUTIssueInstructionHold.lane_disabled_hold view (7588%num) 1 (1298%num) (7587%num) (8324%num) (8333%num)
 B.wen_decl_prefix B.wen_decl_suffix B.wen_drive_prefix B.wen_drive_suffix B.wen_decl_split B.wen_drive_split B.wen_reg_member B.wen_decl_before B.wen_decl_after B.wen_drive_after Node RegisterType SourceType Enable).
Qed.
Theorem issue_controls_hold_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1) :
 is_zero(Store.acc (8324%num)(L.lane_store v0))=true ->
 Store.acc (41617%num)(L.lane_store v1)=Store.acc (41617%num)(L.lane_store v0) /\
 Store.acc (7967%num)(L.lane_store v1)=Store.acc (7967%num)(L.lane_store v0) /\
 Store.acc (7962%num)(L.lane_store v1)=Store.acc (7962%num)(L.lane_store v0) /\
 Store.acc (7963%num)(L.lane_store v1)=Store.acc (7963%num)(L.lane_store v0).
Proof.
 move=> Disabled.
 have Carry_func:=L.lane_current_carry v1 (7594%num) 7 (1298%num) B.func_decl_prefix B.func_decl_suffix (V.view_state v0)(V.view_root v0) B.func_decl_split B.func_decl_after B.func_pending_frame.
 have Next_func:=hold_func v0 Disabled.
 have Carry_fu:=L.lane_current_carry v1 (7596%num) 3 (1298%num) B.fu_decl_prefix B.fu_decl_suffix (V.view_state v0)(V.view_root v0) B.fu_decl_split B.fu_decl_after B.fu_pending_frame.
 have Next_fu:=hold_fu v0 Disabled.
 have Carry_dest:=L.lane_current_carry v1 (7586%num) 5 (1298%num) B.dest_decl_prefix B.dest_decl_suffix (V.view_state v0)(V.view_root v0) B.dest_decl_split B.dest_decl_after B.dest_pending_frame.
 have Next_dest:=hold_dest v0 Disabled.
 have Carry_wen:=L.lane_current_carry v1 (7588%num) 1 (1298%num) B.wen_decl_prefix B.wen_decl_suffix (V.view_state v0)(V.view_root v0) B.wen_decl_split B.wen_decl_after B.wen_pending_frame.
 have Next_wen:=hold_wen v0 Disabled.
 repeat split.
 - by rewrite (K.observed_func v1) (K.observed_func v0) Carry_func Next_func ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 - by rewrite (K.observed_fu v1) (K.observed_fu v0) Carry_fu Next_fu ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 - by rewrite (K.observed_dest v1) (K.observed_dest v0) Carry_dest Next_dest ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 - by rewrite (K.observed_wen v1) (K.observed_wen v0) Carry_wen Next_wen ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Theorem issue_controls_transition_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1) :
 Store.acc (41617%num)(L.lane_store v1)=
 (if is_zero(Store.acc (8324%num)(L.lane_store v0)) then Store.acc (41617%num)(L.lane_store v0)
 else C.fit(Fuint 7)(Store.acc (8336%num)(L.lane_store v0))) /\
 Store.acc (7967%num)(L.lane_store v1)=
 (if is_zero(Store.acc (8324%num)(L.lane_store v0)) then Store.acc (7967%num)(L.lane_store v0)
 else C.fit(Fuint 3)(Store.acc (8337%num)(L.lane_store v0))) /\
 Store.acc (7962%num)(L.lane_store v1)=
 (if is_zero(Store.acc (8324%num)(L.lane_store v0)) then Store.acc (7962%num)(L.lane_store v0)
 else C.fit(Fuint 5)(Store.acc (8332%num)(L.lane_store v0))) /\
 Store.acc (7963%num)(L.lane_store v1)=
 (if is_zero(Store.acc (8324%num)(L.lane_store v0)) then Store.acc (7963%num)(L.lane_store v0)
 else C.fit(Fuint 1)(Store.acc (8333%num)(L.lane_store v0))).
Proof.
 case Capture:(is_zero(Store.acc (8324%num)(L.lane_store v0))).
 - exact (issue_controls_hold_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture).
 - exact (K.issue_controls_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture).
Qed.
Print Assumptions issue_controls_hold_two_views.
Print Assumptions issue_controls_transition_two_views.
End DUTIssueControlHold.
