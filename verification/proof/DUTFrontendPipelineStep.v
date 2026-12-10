From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTFrontendPipelineBindings DUTFrontendPipelineFields DUTFrontendPipelineControlView QueuePacketWriteSemantics.
Module DUTFrontendPipelineStep.
Lemma field_fact te store fields identifier typ word : ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store fields ->
 List.In (identifier,(typ,word)) fields -> TE.vtyp identifier te=typ /\ Store.acc identifier store=word.
Proof. move=> Facts Member. exact ((proj1 (List.Forall_forall _ _) Facts) _ Member). Qed.
Ltac field_type := apply DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type; cbn [DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto.
Ltac pending := apply DUTFrontendPipelineFields.DUTFrontendPipelineFields.statement_pending; cbn [DUTFrontendPipelineFields.DUTFrontendPipelineFields.statements List.In];tauto.
Theorem actual_next_word {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) old input_valid input_ready consume flush :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (DUTFrontendPipelineControl.DUTFrontendPipelineControl.frontier old input_valid input_ready consume flush) ->
 Store.acc (46312%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit (Fuint 64) (if input_valid && input_ready then Store.acc (47213%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc (46312%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Frontier.
 have Capture:=DUTFrontendPipelineControl.DUTFrontendPipelineControl.control_value choices phase [::] _ _ old input_valid input_ready consume flush (47215%num) (Fuint 1) [::input_valid && input_ready]
 Frontier (DUTFrontendPipelineControlView.DUTFrontendPipelineControlView.actual_equations _ _ _ _ _ view) ltac:(cbn [DUTFrontendPipelineControl.DUTFrontendPipelineControl.targets List.In];tauto).
 have WordNode:=QueuePacketWriteSemantics.QueuePacketWriteSemantics.mux_node choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (46311%num) (@Eref VarOrder.T (47215%num)) (47213%num) (46312%num) 64
 ltac:(field_type) ltac:(field_type) Logic.eq_refl
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46311%num) (@Emux VarOrder.T (@Eref VarOrder.T (47215%num)) (@Eref VarOrder.T (47213%num)) (@Eref VarOrder.T (46312%num))) ltac:(pending)).
 have [word [Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view (46312%num) 64 (1344%num)
 DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_decl_prefix DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_decl_suffix DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_drive_prefix DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_drive_suffix DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_driver_body
 DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_decl_split DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_drive_split DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_reg_member DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_decl_before DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_decl_after DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_drive_after.
 change (Some (Store.acc (46311%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=Some word) in Value.
 have Equal:=Some_inj Value. rewrite -Equal (proj2 WordNode)
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref (proj2 Capture)
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Next.
 destruct input_valid,input_ready; exact Next.
Qed.
Theorem actual_next_valid {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) old input_valid input_ready consume flush reset :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (DUTFrontendPipelineControl.DUTFrontendPipelineControl.frontier old input_valid input_ready consume flush) ->
 Store.acc (1343%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::reset] ->
 Store.acc (46314%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 [::if reset || flush then false else (input_valid && input_ready) || (old && ~~consume)].
Proof.
 move=> Frontier Reset.
 have Valid:=DUTFrontendPipelineControl.DUTFrontendPipelineControl.control_value choices phase [::] _ _ old input_valid input_ready consume flush (46313%num) (Fuint 1)
 [::if flush then false else (input_valid && input_ready) || (old && ~~consume)]
 Frontier (DUTFrontendPipelineControlView.DUTFrontendPipelineControlView.actual_equations _ _ _ _ _ view) ltac:(cbn [DUTFrontendPipelineControl.DUTFrontendPipelineControl.targets List.In];tauto).
 have [word [Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view (46314%num) 1 (1344%num)
 DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_prefix DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_suffix DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_drive_prefix DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_drive_suffix DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_driver_body
 DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_split DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_drive_split DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_reg_member DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_before DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_after DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_drive_after.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_driver_body choices phase [::] (LoFormalExpr.LoFormalExpr.ConnectionBody (46314%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 unfold DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_driver_body in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite (proj1 Valid) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Reset (proj2 Valid)
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?Nat.max_id ?subnn ?zext0 in Value.
 destruct reset,flush,input_valid,input_ready,old,consume; cbn in Value; inversion Value; subst word; exact Next.
Qed.
Print Assumptions actual_next_word.
Print Assumptions actual_next_valid.
End DUTFrontendPipelineStep.
