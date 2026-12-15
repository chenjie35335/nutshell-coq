From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTIssueControlBindings DUTIssueControlTypes ALUWritebackPipelineContracts DUTIssueControlContract DUTIssueInstructionHold.
Module DUTIssueControlHold.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac imember := cbn[NutProof.DUTIssueControlBindings.DUTIssueControlBindings.control_equation_statements List.In];tauto.
Ltac itype := apply NutProof.DUTIssueControlContract.DUTIssueControlContract.issue_type;cbn[dut_issue_control_type_frontier List.In];tauto.
Lemma hold_func {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc (7594%num)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (7594%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegisterType : TE.vtyp (7594%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 by itype.
 have SourceType : TE.vtyp (8336%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 by itype.
 have Node : List.In(@Snode VarOrder.T (7593%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8336%num))(@Eref VarOrder.T (7594%num))))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.DUTIssueControlBindings.DUTIssueControlBindings.control_equation_pending. imember. }
 exact(DUTIssueInstructionHold.DUTIssueInstructionHold.lane_disabled_hold view (7594%num) 7 (1298%num) (7593%num) (8324%num) (8336%num)
 NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_decl_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_decl_suffix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_drive_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_drive_suffix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_decl_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_drive_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_reg_member NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_decl_before NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_decl_after NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_drive_after Node RegisterType SourceType Enable).
Qed.
Lemma hold_fu {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc (7596%num)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc (7596%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegisterType : TE.vtyp (7596%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by itype.
 have SourceType : TE.vtyp (8337%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by itype.
 have Node : List.In(@Snode VarOrder.T (7595%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8337%num))(@Eref VarOrder.T (7596%num))))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.DUTIssueControlBindings.DUTIssueControlBindings.control_equation_pending. imember. }
 exact(DUTIssueInstructionHold.DUTIssueInstructionHold.lane_disabled_hold view (7596%num) 3 (1298%num) (7595%num) (8324%num) (8337%num)
 NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_decl_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_decl_suffix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_drive_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_drive_suffix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_decl_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_drive_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_reg_member NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_decl_before NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_decl_after NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_drive_after Node RegisterType SourceType Enable).
Qed.
Lemma hold_dest {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc (7586%num)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc (7586%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegisterType : TE.vtyp (7586%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 by itype.
 have SourceType : TE.vtyp (8332%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 by itype.
 have Node : List.In(@Snode VarOrder.T (7585%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8332%num))(@Eref VarOrder.T (7586%num))))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.DUTIssueControlBindings.DUTIssueControlBindings.control_equation_pending. imember. }
 exact(DUTIssueInstructionHold.DUTIssueInstructionHold.lane_disabled_hold view (7586%num) 5 (1298%num) (7585%num) (8324%num) (8332%num)
 NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_decl_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_decl_suffix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_drive_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_drive_suffix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_decl_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_drive_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_reg_member NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_decl_before NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_decl_after NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_drive_after Node RegisterType SourceType Enable).
Qed.
Lemma hold_wen {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc (7588%num)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (7588%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegisterType : TE.vtyp (7588%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by itype.
 have SourceType : TE.vtyp (8333%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by itype.
 have Node : List.In(@Snode VarOrder.T (7587%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8333%num))(@Eref VarOrder.T (7588%num))))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.DUTIssueControlBindings.DUTIssueControlBindings.control_equation_pending. imember. }
 exact(DUTIssueInstructionHold.DUTIssueInstructionHold.lane_disabled_hold view (7588%num) 1 (1298%num) (7587%num) (8324%num) (8333%num)
 NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_decl_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_decl_suffix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_drive_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_drive_suffix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_decl_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_drive_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_reg_member NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_decl_before NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_decl_after NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_drive_after Node RegisterType SourceType Enable).
Qed.
Theorem issue_controls_hold_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))=true ->
 Store.acc (41617%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)=Store.acc (41617%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) /\
 Store.acc (7967%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)=Store.acc (7967%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) /\
 Store.acc (7962%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)=Store.acc (7962%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) /\
 Store.acc (7963%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)=Store.acc (7963%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0).
Proof.
 move=> Disabled.
 have Carry_func:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (7594%num) 7 (1298%num) NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_decl_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0) NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_decl_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_decl_after NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_pending_frame.
 have Next_func:=hold_func v0 Disabled.
 have Carry_fu:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (7596%num) 3 (1298%num) NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_decl_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0) NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_decl_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_decl_after NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_pending_frame.
 have Next_fu:=hold_fu v0 Disabled.
 have Carry_dest:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (7586%num) 5 (1298%num) NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_decl_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0) NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_decl_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_decl_after NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_pending_frame.
 have Next_dest:=hold_dest v0 Disabled.
 have Carry_wen:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (7588%num) 1 (1298%num) NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_decl_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0) NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_decl_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_decl_after NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_pending_frame.
 have Next_wen:=hold_wen v0 Disabled.
 repeat split.
 - by rewrite (NutProof.DUTIssueControlContract.DUTIssueControlContract.observed_func v1) (NutProof.DUTIssueControlContract.DUTIssueControlContract.observed_func v0) Carry_func Next_func ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 - by rewrite (NutProof.DUTIssueControlContract.DUTIssueControlContract.observed_fu v1) (NutProof.DUTIssueControlContract.DUTIssueControlContract.observed_fu v0) Carry_fu Next_fu ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 - by rewrite (NutProof.DUTIssueControlContract.DUTIssueControlContract.observed_dest v1) (NutProof.DUTIssueControlContract.DUTIssueControlContract.observed_dest v0) Carry_dest Next_dest ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 - by rewrite (NutProof.DUTIssueControlContract.DUTIssueControlContract.observed_wen v1) (NutProof.DUTIssueControlContract.DUTIssueControlContract.observed_wen v0) Carry_wen Next_wen ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Theorem issue_controls_transition_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc (41617%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)=
 (if is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) then Store.acc (41617%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)
 else firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (8336%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))) /\
 Store.acc (7967%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)=
 (if is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) then Store.acc (7967%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)
 else firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc (8337%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))) /\
 Store.acc (7962%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)=
 (if is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) then Store.acc (7962%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)
 else firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc (8332%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))) /\
 Store.acc (7963%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)=
 (if is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) then Store.acc (7963%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)
 else firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (8333%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
Proof.
 case Capture:(is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
 - exact (issue_controls_hold_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture).
 - exact (NutProof.DUTIssueControlContract.DUTIssueControlContract.issue_controls_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture).
Qed.
Print Assumptions issue_controls_hold_two_views.
Print Assumptions issue_controls_transition_two_views.
End DUTIssueControlHold.
