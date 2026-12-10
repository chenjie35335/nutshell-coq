From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTIssuePNPCBindings DUTIssuePNPCTypes DUTIssueInstructionHold.
Module DUTIssuePNPCContract.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=DUTIssuePNPCBindings.DUTIssuePNPCBindings.
Module C:=LoCircuit.LoCircuit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma pc_type {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) id :
 List.In(id,Fuint 39)issue_pnpc_type_frontier -> TE.vtyp id(V.view_types view)=Fuint 39.
Proof. move=> Member. exact(proj1(List.Forall_forall _ _)(issue_pnpc_types_in_view choices phase previous inputs states view)(id,Fuint 39)Member). Qed.
Lemma capture_pc {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store view))=false ->
 Store.acc (7674%num)(C.next_registers(V.view_state view))=C.fit(Fuint 39)(Store.acc (8376%num)(L.lane_store view)).
Proof.
 move=> Enable.
 have RegType : TE.vtyp (7674%num)(V.view_types view)=Fuint 39.
 {apply pc_type. by left. }
 have SourceType : TE.vtyp (8376%num)(V.view_types view)=Fuint 39.
 {apply pc_type. right. by left. }
 have Node : List.In(@Snode VarOrder.T (7673%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8376%num))(@Eref VarOrder.T (7674%num))))(C.pending lo_module_0_stmts).
 {apply B.control_equation_pending. by left. }
 exact(L.lane_enabled_capture view (7674%num) 39 (1298%num) (7673%num) (8324%num) (8376%num)
 B.pc_decl_prefix B.pc_decl_suffix B.pc_drive_prefix B.pc_drive_suffix B.pc_decl_split B.pc_drive_split B.pc_reg_member B.pc_decl_before B.pc_decl_after B.pc_drive_after Node RegType SourceType Enable).
Qed.
Theorem issue_pc_two_views choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store before))=false ->
 Store.acc (7674%num)(L.lane_store after)=C.fit(Fuint 39)(Store.acc (8376%num)(L.lane_store before)).
Proof.
 move=> Enable.
 have Carry:=L.lane_current_carry after (7674%num) 39 (1298%num) B.pc_decl_prefix B.pc_decl_suffix (V.view_state before)(V.view_root before) B.pc_decl_split B.pc_decl_after B.pc_pending_frame.
 by rewrite Carry (capture_pc before Enable).
Qed.
Theorem issue_pc_hold_two_views choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store before))=true ->
 Store.acc (7674%num)(L.lane_store after)=C.fit(Fuint 39)(Store.acc (7674%num)(L.lane_store before)).
Proof.
 move=> Enable.
 have RegType : TE.vtyp (7674%num)(V.view_types before)=Fuint 39.
 {apply pc_type. by left. }
 have SourceType : TE.vtyp (8376%num)(V.view_types before)=Fuint 39.
 {apply pc_type. right. by left. }
 have Node : List.In(@Snode VarOrder.T (7673%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8376%num))(@Eref VarOrder.T (7674%num))))(C.pending lo_module_0_stmts).
 {apply B.control_equation_pending. by left. }
 have Next := DUTIssueInstructionHold.DUTIssueInstructionHold.lane_disabled_hold before (7674%num) 39 (1298%num) (7673%num) (8324%num) (8376%num)
 B.pc_decl_prefix B.pc_decl_suffix B.pc_drive_prefix B.pc_drive_suffix B.pc_decl_split B.pc_drive_split B.pc_reg_member B.pc_decl_before B.pc_decl_after B.pc_drive_after Node RegType SourceType Enable.
 have Carry:=L.lane_current_carry after (7674%num) 39 (1298%num) B.pc_decl_prefix B.pc_decl_suffix (V.view_state before)(V.view_root before) B.pc_decl_split B.pc_decl_after B.pc_pending_frame.
 by rewrite Carry Next.
Qed.
Print Assumptions issue_pc_two_views.
Print Assumptions issue_pc_hold_two_views.
End DUTIssuePNPCContract.
