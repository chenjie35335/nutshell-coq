From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require DUTMemorySelectionGuardsBindings ParameterizedRFTransitionCone DUTMemoryFunctionSelection DUTDecoderLSUNonAtomic.
Module DUTMemoryFunctionSelectedInput.




Local Opaque firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma duplicated_fault_inputs :
 TE.vtyp 50654%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=TE.vtyp 50657%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) /\
 Store.acc 50654%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 50657%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [TA VA]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTMemorySelectionGuardsBindings.DUTMemorySelectionGuardsBindings.statement_by_index 0 Logic.eq_refl)) Logic.eq_refl.
 have [TB VB]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTMemorySelectionGuardsBindings.DUTMemorySelectionGuardsBindings.statement_by_index 1 Logic.eq_refl)) Logic.eq_refl.
 split; first by rewrite TA TB.
 by rewrite VA VB.
Qed.
Lemma function_fu_fault_guard_equal :
 Store.acc 50653%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 50656%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [SameType SameValue]:=duplicated_fault_inputs.
 have [_ VA]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTMemorySelectionGuardsBindings.DUTMemorySelectionGuardsBindings.statement_by_index 2 Logic.eq_refl)) Logic.eq_refl.
 have [_ VB]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTMemorySelectionGuardsBindings.DUTMemorySelectionGuardsBindings.statement_by_index 3 Logic.eq_refl)) Logic.eq_refl.
 rewrite value_binary in VA.
 rewrite value_binary in VB.
 cbn [LoFirrtl.type_of_fexpr] in VA, VB.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VA.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VB.
 rewrite -SameType -SameValue in VB.
 by rewrite VA VB.
Qed.
Lemma fu_one_disables_alu_override :
 DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 is_zero(Store.acc 49991%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 intros FU.
 have [Typ [Width Projection]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 have Identity:low 3(Store.acc 49909%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=Store.acc 49909%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
 { rewrite -Width. exact(low_size _). }
 rewrite Identity FU in Projection.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTMemorySelectionGuardsBindings.DUTMemorySelectionGuardsBindings.statement_by_index 4 Logic.eq_refl)) Logic.eq_refl.
 rewrite value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite Typ !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Projection in Value.
 change (Store.acc 49991%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]) in Value.
 by rewrite Value.
Qed.
Lemma full_lsu_tables :
 DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49908 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50652 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1.
Proof.
 intros FU. have NoOverride:=fu_one_disables_alu_override FU.
 have FaultSame:=function_fu_fault_guard_equal.
 unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 in FU.
 case Fault:(is_zero(Store.acc 50656%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) in FU; last discriminate FU.
 have FunctionFault:is_zero(Store.acc 50653%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite FaultSame Fault.
 split; last exact FU.
 unfold DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49908.
 rewrite NoOverride.
 unfold DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952.
 by rewrite FunctionFault.
Qed.
Theorem input_lsu_selected_row :
 low 7(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))<>from_nat 7 47 ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 ->
 exists selected_guard selected_tag,
 List.In(selected_guard,selected_tag) DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.memory_rows /\
 is_zero(Store.acc selected_guard(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 7 selected_tag.
Proof.
 intros Different FU.
 rewrite (DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)
 (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)
 !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in FU.
 have [_ [_ UF]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 rewrite UF in FU.
 have [NormalFunction NormalFU]:=full_lsu_tables FU.
 have Selected:=DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.normal_lsu_selection
 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.opcode_disables_0 view Different) NormalFU.
 rewrite (DUTQueueFunctionDecoderRoute.DUTQueueFunctionDecoderRoute.queue_input_function view false)
 (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.function_port_source view false)
 !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 have [_ [_ Function]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49908 view.
 rewrite Function NormalFunction.
 exact Selected.
Qed.
End Actual.
Print Assumptions function_fu_fault_guard_equal.
Print Assumptions input_lsu_selected_row.
End DUTMemoryFunctionSelectedInput.
