From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTIssueImmediateBindings DUTIssueImmediateTypes DUTIssueInstructionHold.
Module DUTIssueImmediateContract.




Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Lemma operand_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In(id,Fuint 64)DUTIssueImmediateTypes.DUTIssueImmediateTypes.wires -> TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. move=> Member. exact(DUTIssueImmediateTypes.DUTIssueImmediateTypes.wire_type choices phase previous inputs states view _ _ Member). Qed.
Lemma capture_immediate {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc (7570%num)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (8323%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegType : TE.vtyp (7570%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 {apply operand_type. cbn[DUTIssueImmediateTypes.DUTIssueImmediateTypes.wires List.In];tauto. }
 have SourceType : TE.vtyp (8323%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 {apply operand_type. cbn[DUTIssueImmediateTypes.DUTIssueImmediateTypes.wires List.In];tauto. }
 have Node : List.In(@Snode VarOrder.T (7569%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8323%num))(@Eref VarOrder.T (7570%num))))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.control_equation_pending. cbn[NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.control_equation_statements List.In];tauto. }
 exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_enabled_capture view (7570%num) 64 (1298%num) (7569%num) (8324%num) (8323%num)
 NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_decl_prefix NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_decl_suffix NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_drive_prefix NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_drive_suffix NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_decl_split NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_drive_split NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_reg_member NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_decl_before NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_decl_after NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_drive_after Node RegType SourceType Enable).
Qed.
Theorem issue_immediate_two_views choices first_phase phase older first_inputs middle inputs states
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 Store.acc (7570%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (8323%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=> Enable.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7570%num) 64 (1298%num) NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_decl_prefix NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before) NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_decl_split NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_decl_after NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_pending_frame.
 by rewrite Carry (capture_immediate before Enable).
Qed.
Print Assumptions issue_immediate_two_views.

Lemma hold_immediate {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc (7570%num)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (7570%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegType : TE.vtyp (7570%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 {apply operand_type. cbn[DUTIssueImmediateTypes.DUTIssueImmediateTypes.wires List.In];tauto. }
 have SourceType : TE.vtyp (8323%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 {apply operand_type. cbn[DUTIssueImmediateTypes.DUTIssueImmediateTypes.wires List.In];tauto. }
 have Node : List.In(@Snode VarOrder.T (7569%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8323%num))(@Eref VarOrder.T (7570%num))))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.control_equation_pending. cbn[NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.control_equation_statements List.In];tauto. }
 exact(NutProof.DUTIssueInstructionHold.DUTIssueInstructionHold.lane_disabled_hold view (7570%num) 64 (1298%num) (7569%num) (8324%num) (8323%num)
 NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_decl_prefix NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_decl_suffix NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_drive_prefix NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_drive_suffix NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_decl_split NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_drive_split NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_reg_member NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_decl_before NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_decl_after NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_drive_after Node RegType SourceType Enable).
Qed.
Theorem issue_immediate_hold_two_views choices first_phase phase older first_inputs middle inputs states
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc (7570%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (7570%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=> Enable.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7570%num) 64 (1298%num) NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_decl_prefix NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before) NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_decl_split NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_decl_after NutProof.DUTIssueImmediateBindings.DUTIssueImmediateBindings.immediate_pending_frame.
 by rewrite Carry (hold_immediate before Enable).
Qed.
Print Assumptions issue_immediate_hold_two_views.
Theorem issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc (7570%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)=
 (if is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))
 then firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (7570%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))
 else firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (8323%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
Proof.
 case Capture:(is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
 - exact (issue_immediate_hold_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture).
 - exact (issue_immediate_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture).
Qed.
Print Assumptions issue_immediate_transition_two_views.
End DUTIssueImmediateContract.
