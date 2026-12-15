From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTIssuePCBindings DUTIssuePCTypes DUTIssueInstructionHold.
Module DUTIssuePCContract.




Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Lemma pc_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In(id,Fuint 39)issue_pc_type_frontier -> TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39.
Proof. move=> Member. exact(proj1(List.Forall_forall _ _)(issue_pc_types_in_view choices phase previous inputs states view)(id,Fuint 39)Member). Qed.
Lemma capture_pc {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc (7676%num)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc (8377%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegType : TE.vtyp (7676%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39.
 {apply pc_type. by left. }
 have SourceType : TE.vtyp (8377%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39.
 {apply pc_type. right. by left. }
 have Node : List.In(@Snode VarOrder.T (7675%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8377%num))(@Eref VarOrder.T (7676%num))))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.DUTIssuePCBindings.DUTIssuePCBindings.control_equation_pending. by left. }
 exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_enabled_capture view (7676%num) 39 (1298%num) (7675%num) (8324%num) (8377%num)
 NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_decl_prefix NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_decl_suffix NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_drive_prefix NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_drive_suffix NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_decl_split NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_drive_split NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_reg_member NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_decl_before NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_decl_after NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_drive_after Node RegType SourceType Enable).
Qed.
Theorem issue_pc_two_views choices first_phase phase older first_inputs middle inputs states
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 Store.acc (7676%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc (8377%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=> Enable.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7676%num) 39 (1298%num) NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_decl_prefix NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before) NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_decl_split NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_decl_after NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_pending_frame.
 by rewrite Carry (capture_pc before Enable).
Qed.
Theorem issue_pc_hold_two_views choices first_phase phase older first_inputs middle inputs states
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc (7676%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc (7676%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=> Enable.
 have RegType : TE.vtyp (7676%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types before)=Fuint 39.
 {apply pc_type. by left. }
 have SourceType : TE.vtyp (8377%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types before)=Fuint 39.
 {apply pc_type. right. by left. }
 have Node : List.In(@Snode VarOrder.T (7675%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8377%num))(@Eref VarOrder.T (7676%num))))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.DUTIssuePCBindings.DUTIssuePCBindings.control_equation_pending. by left. }
 have Next := DUTIssueInstructionHold.DUTIssueInstructionHold.lane_disabled_hold before (7676%num) 39 (1298%num) (7675%num) (8324%num) (8377%num)
 NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_decl_prefix NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_decl_suffix NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_drive_prefix NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_drive_suffix NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_decl_split NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_drive_split NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_reg_member NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_decl_before NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_decl_after NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_drive_after Node RegType SourceType Enable.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7676%num) 39 (1298%num) NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_decl_prefix NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before) NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_decl_split NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_decl_after NutProof.DUTIssuePCBindings.DUTIssuePCBindings.pc_pending_frame.
 by rewrite Carry Next.
Qed.
Print Assumptions issue_pc_two_views.
Print Assumptions issue_pc_hold_two_views.
End DUTIssuePCContract.
