From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 DUTIssueInstructionBindings DUTIssueInstructionContract RFWriteCone ALUWritebackPipelineContracts
 TLBRegisterProjection.
Module DUTIssueInstructionHold.
Import ActualRegisterLane.ActualRegisterLane.




Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Lemma lane_disabled_hold {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 identifier width clk node enable source decl_prefix decl_suffix drive_prefix drive_suffix :
 lo_module_0_stmts = decl_prefix ++ @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register identifier width clk)::decl_suffix ->
 lo_module_0_stmts = drive_prefix ++ @Sfcnct VarOrder.T identifier (@Eref VarOrder.T node)::drive_suffix ->
 identifier \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts ->
 all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier) decl_prefix = true -> all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier) decl_suffix = true ->
 all (register_outside identifier) drive_suffix = true ->
 List.In (@Snode VarOrder.T node (@Emux VarOrder.T (@Eref VarOrder.T enable)
 (@Eref VarOrder.T source) (@Eref VarOrder.T identifier))) (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint width -> TE.vtyp source (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint width ->
 is_zero (Store.acc enable (lane_store view)) = true ->
 Store.acc identifier (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint width) (Store.acc identifier (lane_store view)).
Proof.
 move=> Declaration Driver Member Before After Tail Node RegisterType SourceType Enable.
 have [word [Value Next]] := lane_driver_value view identifier width clk decl_prefix decl_suffix drive_prefix drive_suffix
 (@Eref VarOrder.T node) Declaration Driver Member Before After Tail.
 change (Some (Store.acc node (lane_store view)) = Some word) in Value.
 have Word := Some_inj Value. rewrite -Word in Next.
 have Equation := ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view node _ Node.
 have [Typ Sink] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (lane_store view) _ _ Equation Logic.eq_refl.
 rewrite RFWriteCone.RFWriteCone.value_mux in Sink. cbn [LoFirrtl.type_of_fexpr] in Sink.
 rewrite SourceType RegisterType !RFWriteCone.RFWriteCone.value_ref Enable maxnn Nat.max_id subnn !zext0 in Sink.
 rewrite Next Sink. apply ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Lemma hold_instruction {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc (7678%num)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (7678%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegType : TE.vtyp (7678%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 {apply DUTIssueInstructionContract.DUTIssueInstructionContract.instruction_type. by left. }
 have SourceType : TE.vtyp (8378%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 {apply DUTIssueInstructionContract.DUTIssueInstructionContract.instruction_type. right. by left. }
 have Node : List.In(@Snode VarOrder.T (7677%num)(@Emux VarOrder.T (@Eref VarOrder.T (8324%num))(@Eref VarOrder.T (8378%num))(@Eref VarOrder.T (7678%num))))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.control_equation_pending. by left. }
 exact(lane_disabled_hold view (7678%num) 64 (1298%num) (7677%num) (8324%num) (8378%num)
 NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_decl_prefix NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_decl_suffix NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_drive_prefix NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_drive_suffix NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_decl_split NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_drive_split NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_reg_member NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_decl_before NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_decl_after NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_drive_after Node RegType SourceType Enable).
Qed.
Theorem issue_instruction_hold_two_views choices first_phase phase older first_inputs middle inputs states
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc (7678%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (7678%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=> Enable.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7678%num) 64 (1298%num) NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_decl_prefix NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before) NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_decl_split NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_decl_after NutProof.DUTIssueInstructionBindings.DUTIssueInstructionBindings.instr_pending_frame.
 by rewrite Carry (hold_instruction before Enable).
Qed.
Theorem issue_instruction_transition_two_views choices first_phase phase older first_inputs middle inputs states
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 Store.acc (7678%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
   (if is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))
    then Store.acc (7678%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)
    else Store.acc (8378%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 case Enable: (is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))).
 - exact (issue_instruction_hold_two_views choices first_phase phase older first_inputs middle inputs states before after Enable).
 - exact (DUTIssueInstructionContract.DUTIssueInstructionContract.issue_instruction_two_views
     choices first_phase phase older first_inputs middle inputs states before after Enable).
Qed.
Print Assumptions issue_instruction_transition_two_views.
Print Assumptions lane_disabled_hold.
Print Assumptions hold_instruction.
Print Assumptions issue_instruction_hold_two_views.
End DUTIssueInstructionHold.
