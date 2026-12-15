From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTIssueControlBindings DUTIssueControlTypes ALUWritebackPipelineContracts.
Module DUTIssueControlContract.




Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac imember := cbn[NutProof.DUTIssueControlBindings.DUTIssueControlBindings.control_equation_statements List.In];tauto.
Lemma issue_type {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier width :
 List.In(identifier,Fuint width) dut_issue_control_type_frontier -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width.
Proof. move=> Member. exact(proj1(List.Forall_forall _ _) (dut_issue_control_types_in_view choices phase previous inputs states view) (identifier,Fuint width) Member). Qed.
Ltac itype := apply issue_type;cbn[dut_issue_control_type_frontier List.In];tauto.
Lemma issue_reference {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source width :
 List.In(@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) NutProof.DUTIssueControlBindings.DUTIssueControlBindings.control_equation_statements ->
 List.In(sink,Fuint width) dut_issue_control_type_frontier ->
 Store.acc sink (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint width)(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=> Member Typ. apply(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source width);[exact(NutProof.DUTIssueControlBindings.DUTIssueControlBindings.control_equation_pending _ Member)|exact(issue_type view _ _ Typ)]. Qed.
Ltac iref := apply issue_reference;[imember|cbn[dut_issue_control_type_frontier List.In];tauto].
Lemma capture_func {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc (7594%num)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (8336%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegisterType : TE.vtyp (7594%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 by itype.
 have SourceType : TE.vtyp (8336%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 by itype.
 have Node : List.In(@Snode VarOrder.T (7593%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8336%num))(@Eref VarOrder.T (7594%num))))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.DUTIssueControlBindings.DUTIssueControlBindings.control_equation_pending. imember. }
 exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_enabled_capture view (7594%num) 7 (1298%num) (7593%num) (8324%num) (8336%num)
 NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_decl_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_decl_suffix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_drive_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_drive_suffix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_decl_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_drive_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_reg_member NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_decl_before NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_decl_after NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_drive_after Node RegisterType SourceType Enable).
Qed.
Lemma capture_fu {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc (7596%num)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc (8337%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegisterType : TE.vtyp (7596%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by itype.
 have SourceType : TE.vtyp (8337%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by itype.
 have Node : List.In(@Snode VarOrder.T (7595%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8337%num))(@Eref VarOrder.T (7596%num))))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.DUTIssueControlBindings.DUTIssueControlBindings.control_equation_pending. imember. }
 exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_enabled_capture view (7596%num) 3 (1298%num) (7595%num) (8324%num) (8337%num)
 NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_decl_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_decl_suffix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_drive_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_drive_suffix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_decl_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_drive_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_reg_member NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_decl_before NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_decl_after NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_drive_after Node RegisterType SourceType Enable).
Qed.
Lemma capture_dest {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc (7586%num)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc (8332%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegisterType : TE.vtyp (7586%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 by itype.
 have SourceType : TE.vtyp (8332%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 by itype.
 have Node : List.In(@Snode VarOrder.T (7585%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8332%num))(@Eref VarOrder.T (7586%num))))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.DUTIssueControlBindings.DUTIssueControlBindings.control_equation_pending. imember. }
 exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_enabled_capture view (7586%num) 5 (1298%num) (7585%num) (8324%num) (8332%num)
 NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_decl_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_decl_suffix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_drive_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_drive_suffix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_decl_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_drive_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_reg_member NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_decl_before NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_decl_after NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_drive_after Node RegisterType SourceType Enable).
Qed.
Lemma capture_wen {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc (7588%num)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (8333%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegisterType : TE.vtyp (7588%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by itype.
 have SourceType : TE.vtyp (8333%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by itype.
 have Node : List.In(@Snode VarOrder.T (7587%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8333%num))(@Eref VarOrder.T (7588%num))))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.DUTIssueControlBindings.DUTIssueControlBindings.control_equation_pending. imember. }
 exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_enabled_capture view (7588%num) 1 (1298%num) (7587%num) (8324%num) (8333%num)
 NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_decl_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_decl_suffix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_drive_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_drive_suffix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_decl_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_drive_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_reg_member NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_decl_before NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_decl_after NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_drive_after Node RegisterType SourceType Enable).
Qed.
Lemma observed_func {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (41617%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (7594%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have First : Store.acc (7966%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (7594%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by iref.
 have Second : Store.acc (41617%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (7966%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by iref.
 by rewrite Second First ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Lemma observed_fu {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (7967%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc (7596%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 iref.
Qed.
Lemma observed_dest {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (7962%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc (7586%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 iref.
Qed.
Lemma observed_wen {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (7963%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (7588%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 iref.
Qed.
Theorem issue_controls_two_views choices first_phase phase older first_inputs middle inputs states
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
Store.acc (41617%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (8336%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) /\
Store.acc (7967%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc (8337%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) /\
Store.acc (7962%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc (8332%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) /\
Store.acc (7963%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (8333%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=> Enable.
 have Carry_func:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7594%num) 7 (1298%num) NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_decl_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before) NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_decl_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_decl_after NutProof.DUTIssueControlBindings.DUTIssueControlBindings.func_pending_frame.
 have Next_func:=capture_func before Enable.
 have Carry_fu:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7596%num) 3 (1298%num) NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_decl_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before) NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_decl_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_decl_after NutProof.DUTIssueControlBindings.DUTIssueControlBindings.fu_pending_frame.
 have Next_fu:=capture_fu before Enable.
 have Carry_dest:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7586%num) 5 (1298%num) NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_decl_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before) NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_decl_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_decl_after NutProof.DUTIssueControlBindings.DUTIssueControlBindings.dest_pending_frame.
 have Next_dest:=capture_dest before Enable.
 have Carry_wen:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7588%num) 1 (1298%num) NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_decl_prefix NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before) NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_decl_split NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_decl_after NutProof.DUTIssueControlBindings.DUTIssueControlBindings.wen_pending_frame.
 have Next_wen:=capture_wen before Enable.
 repeat split.
- by rewrite observed_func Carry_func Next_func ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
- by rewrite observed_fu Carry_fu Next_fu ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
- by rewrite observed_dest Carry_dest Next_dest ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
- by rewrite observed_wen Carry_wen Next_wen ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Print Assumptions issue_controls_two_views.
End DUTIssueControlContract.
