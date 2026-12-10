From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane CSRExceptionEXField15Bindings CSRExceptionEXField15Types DUTIssueInstructionHold.
Module CSRExceptionEXField15Contract.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma operand_type {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In(id,Fuint 1)CSRExceptionEXField15Types.CSRExceptionEXField15Types.wires -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. move=> Member. exact(CSRExceptionEXField15Types.CSRExceptionEXField15Types.wire_type choices phase previous inputs states view _ _ Member). Qed.
Lemma capture_immediate {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc (7666%num)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (8372%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegType : TE.vtyp (7666%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 {apply operand_type. cbn[CSRExceptionEXField15Types.CSRExceptionEXField15Types.wires List.In];tauto. }
 have SourceType : TE.vtyp (8372%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 {apply operand_type. cbn[CSRExceptionEXField15Types.CSRExceptionEXField15Types.wires List.In];tauto. }
 have Node : List.In(@Snode VarOrder.T (7665%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8372%num))(@Eref VarOrder.T (7666%num))))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.control_equation_pending. cbn[CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.control_equation_statements List.In];tauto. }
 exact(ActualRegisterLane.ActualRegisterLane.lane_enabled_capture view (7666%num) 1 (1298%num) (7665%num) (8324%num) (8372%num)
 CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_decl_prefix CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_decl_suffix CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_drive_prefix CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_drive_suffix CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_decl_split CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_drive_split CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_reg_member CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_decl_before CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_decl_after CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_drive_after Node RegType SourceType Enable).
Qed.
Theorem issue_immediate_two_views choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 Store.acc (7666%num)(ActualRegisterLane.ActualRegisterLane.lane_store after)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (8372%num)(ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=> Enable.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7666%num) 1 (1298%num) CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_decl_prefix CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_decl_suffix (ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.ActualFlatEdgeView.view_root before) CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_decl_split CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_decl_after CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_pending_frame.
 by rewrite Carry (capture_immediate before Enable).
Qed.
Print Assumptions issue_immediate_two_views.
Lemma hold_immediate {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc (7666%num)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (7666%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegType : TE.vtyp (7666%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 {apply operand_type. cbn[CSRExceptionEXField15Types.CSRExceptionEXField15Types.wires List.In];tauto. }
 have SourceType : TE.vtyp (8372%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 {apply operand_type. cbn[CSRExceptionEXField15Types.CSRExceptionEXField15Types.wires List.In];tauto. }
 have Node : List.In(@Snode VarOrder.T (7665%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8372%num))(@Eref VarOrder.T (7666%num))))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.control_equation_pending. cbn[CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.control_equation_statements List.In];tauto. }
 exact(DUTIssueInstructionHold.DUTIssueInstructionHold.lane_disabled_hold view (7666%num) 1 (1298%num) (7665%num) (8324%num) (8372%num)
 CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_decl_prefix CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_decl_suffix CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_drive_prefix CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_drive_suffix CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_decl_split CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_drive_split CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_reg_member CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_decl_before CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_decl_after CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_drive_after Node RegType SourceType Enable).
Qed.
Theorem issue_immediate_hold_two_views choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc (7666%num)(ActualRegisterLane.ActualRegisterLane.lane_store after)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (7666%num)(ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=> Enable.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7666%num) 1 (1298%num) CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_decl_prefix CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_decl_suffix (ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.ActualFlatEdgeView.view_root before) CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_decl_split CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_decl_after CSRExceptionEXField15Bindings.CSRExceptionEXField15Bindings.immediate_pending_frame.
 by rewrite Carry (hold_immediate before Enable).
Qed.
Print Assumptions issue_immediate_hold_two_views.
Theorem issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc (7666%num)(ActualRegisterLane.ActualRegisterLane.lane_store v1)=
 (if is_zero(Store.acc (8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))
 then LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (7666%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))
 else LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (8372%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))).
Proof.
 case Capture:(is_zero(Store.acc (8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))).
 - exact (issue_immediate_hold_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture).
 - exact (issue_immediate_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture).
Qed.
Print Assumptions issue_immediate_transition_two_views.
End CSRExceptionEXField15Contract.
