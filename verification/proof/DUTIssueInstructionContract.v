From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTIssueInstructionBindings DUTIssueInstructionTypes.
Module DUTIssueInstructionContract.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=DUTIssueInstructionBindings.DUTIssueInstructionBindings.
Module C:=LoCircuit.LoCircuit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma instruction_type {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) id :
 List.In(id,Fuint 64)issue_instruction_type_frontier -> TE.vtyp id(V.view_types view)=Fuint 64.
Proof. move=> Member. exact(proj1(List.Forall_forall _ _)(issue_instruction_types_in_view choices phase previous inputs states view)(id,Fuint 64)Member). Qed.
Lemma capture_instruction {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store view))=false ->
 Store.acc (7678%num)(C.next_registers(V.view_state view))=C.fit(Fuint 64)(Store.acc (8378%num)(L.lane_store view)).
Proof.
 move=> Enable.
 have RegType : TE.vtyp (7678%num)(V.view_types view)=Fuint 64.
 {apply instruction_type. by left. }
 have SourceType : TE.vtyp (8378%num)(V.view_types view)=Fuint 64.
 {apply instruction_type. right. by left. }
 have Node : List.In(@Snode VarOrder.T (7677%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8378%num))(@Eref VarOrder.T (7678%num))))(C.pending lo_module_0_stmts).
 {apply B.control_equation_pending. by left. }
 exact(L.lane_enabled_capture view (7678%num) 64 (1298%num) (7677%num) (8324%num) (8378%num)
 B.instr_decl_prefix B.instr_decl_suffix B.instr_drive_prefix B.instr_drive_suffix B.instr_decl_split B.instr_drive_split B.instr_reg_member B.instr_decl_before B.instr_decl_after B.instr_drive_after Node RegType SourceType Enable).
Qed.
Theorem issue_instruction_two_views choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store before))=false ->
 Store.acc (7678%num)(L.lane_store after)=C.fit(Fuint 64)(Store.acc (8378%num)(L.lane_store before)).
Proof.
 move=> Enable.
 have Carry:=L.lane_current_carry after (7678%num) 64 (1298%num) B.instr_decl_prefix B.instr_decl_suffix (V.view_state before)(V.view_root before) B.instr_decl_split B.instr_decl_after B.instr_pending_frame.
 by rewrite Carry (capture_instruction before Enable).
Qed.
Corollary add_instruction_two_views choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(L.lane_store before))=false ->
 Store.acc (8378%num)(L.lane_store before)=from_nat 64 3211443 ->
 Store.acc (7678%num)(L.lane_store after)=from_nat 64 3211443.
Proof.
 move=> Enable ADD.
 by rewrite(issue_instruction_two_views choices first_phase phase older first_inputs middle inputs states before after Enable) ADD.
Qed.
Print Assumptions capture_instruction.
Print Assumptions issue_instruction_two_views.
Print Assumptions add_instruction_two_views.
End DUTIssueInstructionContract.
