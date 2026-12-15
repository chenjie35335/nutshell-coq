From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone LoExpressionFacts DUTBitwiseFunctionSelection DUTFunctionPriorityLane0 DUTFunctionPriorityLane1 CSRRegisterSourceKindBindings DUTClassBitPatternTags.
Module SLTUFunctionFaultClear.



Definition operations : seq nat := [::3].
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Lemma value_clear_0 op store : List.In op operations ->
 DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49908 store=from_nat 7 op -> is_zero (Store.acc (50653%num) store)=true.
Proof.
 intros Class Selected. case Clear:(is_zero (Store.acc (50653%num) store)); first reflexivity.
 unfold DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49908 , DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49990 , DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49993 , DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49995 , DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49992 , DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952 in Selected.
 rewrite Clear in Selected.
 unfold operations in Class.
 destruct Class as [Same|False]; try contradiction; subst op;
 destruct (is_zero (Store.acc (49991%num) store)) in Selected;
 destruct (is_zero (Store.acc (49994%num) store)) in Selected;
 destruct (is_zero (Store.acc (49996%num) store)) in Selected;
 destruct (is_zero (Store.acc (50000%num) store)) in Selected;
 destruct (is_zero (Store.acc (50004%num) store)) in Selected;
 vm_compute in Selected; discriminate Selected.
Qed.
Lemma value_clear_1 op store : List.In op operations ->
 DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48522 store=from_nat 7 op -> is_zero (Store.acc (49268%num) store)=true.
Proof.
 intros Class Selected. case Clear:(is_zero (Store.acc (49268%num) store)); first reflexivity.
 unfold DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48522 , DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48605 , DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48608 , DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48610 , DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48607 , DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48567 in Selected.
 rewrite Clear in Selected.
 unfold operations in Class.
 destruct Class as [Same|False]; try contradiction; subst op;
 destruct (is_zero (Store.acc (48606%num) store)) in Selected;
 destruct (is_zero (Store.acc (48609%num) store)) in Selected;
 destruct (is_zero (Store.acc (48611%num) store)) in Selected;
 destruct (is_zero (Store.acc (48615%num) store)) in Selected;
 destruct (is_zero (Store.acc (48619%num) store)) in Selected;
 vm_compute in Selected; discriminate Selected.
Qed.
Lemma second_fault_copy {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (49268%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 Store.acc (49274%num) (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have N49275:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49275%num) _ ltac:(apply NutProof.CSRRegisterSourceKindBindings.CSRRegisterSourceKindBindings.pending;unfold NutProof.CSRRegisterSourceKindBindings.CSRRegisterSourceKindBindings.statements;do 0 right;left;reflexivity).
 have [T49275 E49275]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (49275%num) _ N49275 Logic.eq_refl.
 have N49274:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49274%num) _ ltac:(apply NutProof.CSRRegisterSourceKindBindings.CSRRegisterSourceKindBindings.pending;unfold NutProof.CSRRegisterSourceKindBindings.CSRRegisterSourceKindBindings.statements;do 1 right;left;reflexivity).
 have [T49274 E49274]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (49274%num) _ N49274 Logic.eq_refl.
 have N49269:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49269%num) _ ltac:(apply NutProof.CSRRegisterSourceKindBindings.CSRRegisterSourceKindBindings.pending;unfold NutProof.CSRRegisterSourceKindBindings.CSRRegisterSourceKindBindings.statements;do 2 right;left;reflexivity).
 have [T49269 E49269]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (49269%num) _ N49269 Logic.eq_refl.
 have N49268:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49268%num) _ ltac:(apply NutProof.CSRRegisterSourceKindBindings.CSRRegisterSourceKindBindings.pending;unfold NutProof.CSRRegisterSourceKindBindings.CSRRegisterSourceKindBindings.statements;do 3 right;left;reflexivity).
 have [T49268 E49268]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (49268%num) _ N49268 Logic.eq_refl.
 rewrite E49268 E49274 !LoExpressionFacts.value_binary.
 cbn [LoFirrtl.type_of_fexpr]. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref T49269 T49275 E49269 E49275.
 reflexivity.
Qed.
Theorem actual_clear_0 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 List.In op operations -> Store.acc (49908%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 op ->
 is_zero (Store.acc (50659%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 intros Class Selected. have [_ [Size Value]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49908 view.
 rewrite (DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ Size) Selected in Value.
 have Clear:=value_clear_0 op _ Class (Logic.eq_sym Value).
 rewrite (proj1 (DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.fault_copies view)) in Clear. exact Clear.
Qed.
Print Assumptions actual_clear_0.
Theorem actual_clear_1 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 List.In op operations -> Store.acc (48522%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 op ->
 is_zero (Store.acc (49274%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 intros Class Selected. have [_ [Size Value]]:=DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.field_48522 view.
 rewrite (DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ Size) Selected in Value.
 have Clear:=value_clear_1 op _ Class (Logic.eq_sym Value).
 rewrite (second_fault_copy view) in Clear. exact Clear.
Qed.
Print Assumptions actual_clear_1.
Definition function_id second:VarOrder.T:=if second then 48522%num else 49908%num.
Theorem selected_comparison_fault_clear {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)second:
 Store.acc(function_id second)(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 3 ->
 is_zero(Store.acc(DUTClassBitPatternTags.DUTClassBitPatternTags.fault_id second)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Selected. destruct second.
 - exact(actual_clear_1 view 3 (or_introl Logic.eq_refl) Selected).
 - exact(actual_clear_0 view 3 (or_introl Logic.eq_refl) Selected).
Qed.
Print Assumptions selected_comparison_fault_clear.
End SLTUFunctionFaultClear.
