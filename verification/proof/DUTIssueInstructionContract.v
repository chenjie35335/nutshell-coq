From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTIssueInstructionBindings DUTIssueInstructionTypes.
Module DUTIssueInstructionContract.




Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Lemma instruction_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In(id,Fuint 64)issue_instruction_type_frontier -> TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. move=> Member. exact(proj1(List.Forall_forall _ _)(issue_instruction_types_in_view choices phase previous inputs states view)(id,Fuint 64)Member). Qed.
Lemma capture_instruction {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc (7678%num)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (8378%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegType : TE.vtyp (7678%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 {apply instruction_type. by left. }
 have SourceType : TE.vtyp (8378%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 {apply instruction_type. right. by left. }
 have Node : List.In(@Snode VarOrder.T (7677%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8378%num))(@Eref VarOrder.T (7678%num))))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.control_equation_pending. by left. }
 exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_enabled_capture view (7678%num) 64 (1298%num) (7677%num) (8324%num) (8378%num)
 NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_decl_prefix NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_decl_suffix NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_drive_prefix NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_drive_suffix NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_decl_split NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_drive_split NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_reg_member NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_decl_before NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_decl_after NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_drive_after Node RegType SourceType Enable).
Qed.
Theorem issue_instruction_two_views choices first_phase phase older first_inputs middle inputs states
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 Store.acc (7678%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (8378%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=> Enable.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7678%num) 64 (1298%num) NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_decl_prefix NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before) NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_decl_split NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_decl_after NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_pending_frame.
 by rewrite Carry (capture_instruction before Enable).
Qed.
Corollary add_instruction_two_views choices first_phase phase older first_inputs middle inputs states
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 Store.acc (8378%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 64 3211443 ->
 Store.acc (7678%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 64 3211443.
Proof.
 move=> Enable ADD.
 by rewrite(issue_instruction_two_views choices first_phase phase older first_inputs middle inputs states before after Enable) ADD.
Qed.
Print Assumptions capture_instruction.
Print Assumptions issue_instruction_two_views.
Print Assumptions add_instruction_two_views.
End DUTIssueInstructionContract.
