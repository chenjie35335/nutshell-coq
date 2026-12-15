From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane WBUInstructionBindings WBUInstructionTypes ALUWritebackPipelineContracts.
Module WBUInstructionContract.




Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac imember := cbn[NutProof.WBUInstructionBindings.WBUInstructionBindings.control_equation_statements List.In];tauto.
Lemma issue_type {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier width :
 List.In(identifier,Fuint width) wbu_instruction_type_frontier -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width.
Proof. move=> Member. exact(proj1(List.Forall_forall _ _) (wbu_instruction_types_in_view choices phase previous inputs states view) (identifier,Fuint width) Member). Qed.
Ltac itype := apply issue_type;cbn[wbu_instruction_type_frontier List.In];tauto.
Lemma issue_reference {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source width :
 List.In(@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) NutProof.WBUInstructionBindings.WBUInstructionBindings.control_equation_statements ->
 List.In(sink,Fuint width) wbu_instruction_type_frontier ->
 Store.acc sink (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint width)(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=> Member Typ. apply(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source width);[exact(NutProof.WBUInstructionBindings.WBUInstructionBindings.control_equation_pending _ Member)|exact(issue_type view _ _ Typ)]. Qed.
Ltac iref := apply issue_reference;[imember|cbn[wbu_instruction_type_frontier List.In];tauto].
Lemma capture_instruction {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8256%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc (7566%num)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (8317%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegisterType : TE.vtyp (7566%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by itype.
 have SourceType : TE.vtyp (8317%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by itype.
 have Node : List.In(@Snode VarOrder.T (7565%num)(@Emux VarOrder.T (@Eref VarOrder.T (8256%num))(@Eref VarOrder.T (8317%num))(@Eref VarOrder.T (7566%num))))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.WBUInstructionBindings.WBUInstructionBindings.control_equation_pending. imember. }
 exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_enabled_capture view (7566%num) 64 (1298%num) (7565%num) (8256%num) (8317%num)
 NutProof.WBUInstructionBindings.WBUInstructionBindings.instruction_decl_prefix NutProof.WBUInstructionBindings.WBUInstructionBindings.instruction_decl_suffix NutProof.WBUInstructionBindings.WBUInstructionBindings.instruction_drive_prefix NutProof.WBUInstructionBindings.WBUInstructionBindings.instruction_drive_suffix NutProof.WBUInstructionBindings.WBUInstructionBindings.instruction_decl_split NutProof.WBUInstructionBindings.WBUInstructionBindings.instruction_drive_split NutProof.WBUInstructionBindings.WBUInstructionBindings.instruction_reg_member NutProof.WBUInstructionBindings.WBUInstructionBindings.instruction_decl_before NutProof.WBUInstructionBindings.WBUInstructionBindings.instruction_decl_after NutProof.WBUInstructionBindings.WBUInstructionBindings.instruction_drive_after Node RegisterType SourceType Enable).
Qed.
Theorem wbu_instruction_two_views choices first_phase phase older first_inputs middle inputs states
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8256%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 Store.acc (7920%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (7678%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=> Enable.
 have Next := capture_instruction before Enable.
 have Carry := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7566%num) 64 (1298%num) NutProof.WBUInstructionBindings.WBUInstructionBindings.instruction_decl_prefix NutProof.WBUInstructionBindings.WBUInstructionBindings.instruction_decl_suffix
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before) NutProof.WBUInstructionBindings.WBUInstructionBindings.instruction_decl_split NutProof.WBUInstructionBindings.WBUInstructionBindings.instruction_decl_after NutProof.WBUInstructionBindings.WBUInstructionBindings.instruction_pending_frame.
 have Output : Store.acc (7920%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (7566%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)) by iref.
 have Source : Store.acc (8317%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (8008%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) by iref.
 have EXU : Store.acc (8008%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (7678%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) by iref.
 by rewrite Output Carry Next Source EXU !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Print Assumptions wbu_instruction_two_views.
End WBUInstructionContract.
