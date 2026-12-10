From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane ActualSelectedNodeEquations ValueFlowCertificates ValueFlowTypedTargets DUTSretNormalDecodeBindings NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone LoExpressionFacts.
Module DUTSretNormalDecode.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result ValueFlowCertificates.ValueFlowCertificates.run_value_flow.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id typ :
 List.In (id,typ) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.fields -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.canonical_fields. unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.checked_fields in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Theorem actual_function0 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (48390%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_N 64 270532723 ->
 Store.acc (48462%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 7.
Proof.
 move=>Instruction. pose te:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.nodes0 DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.source_nodes0 DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.nodes_pending0.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.frontier0.
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.frontier0. constructor;first exact (conj (field_type view (48390%num) (Fuint 64) ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.fields;do 0 right;left;reflexivity)) Instruction). constructor. }
 have Check50652:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.certificate0 ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.targets0;do 0 right;left;reflexivity).
 have [T50652 E50652]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.frontier0 DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.nodes0 (50652%num) (Fuint 7) (zeros 7) choices phase [::] te store Front Facts Check50652.
 have Check50655:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.certificate0 ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.targets0;do 1 right;left;reflexivity).
 have [T50655 E50655]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.frontier0 DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.nodes0 (50655%num) (Fuint 3) (from_nat 3 3) choices phase [::] te store Front Facts Check50655.
 have N49952:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49952%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 992 right;left;reflexivity)).
 have [T49952 E49952]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (49952%num) _ N49952 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T49952. rewrite T50652 in T49952. change (TE.vtyp (49952%num) te=Fuint 7) in T49952.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E49952. cbn [LoFirrtl.type_of_fexpr] in E49952. rewrite T50652 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E50652 in E49952.
 have V49952:Store.acc (49952%num) store=zeros 7.
 { case:(is_zero (Store.acc (50653%num) store)) in E49952;exact E49952. }
 have N49909:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49909%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 993 right;left;reflexivity)).
 have [T49909 E49909]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (49909%num) _ N49909 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T49909. rewrite T50655 in T49909. change (TE.vtyp (49909%num) te=Fuint 3) in T49909.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E49909. cbn [LoFirrtl.type_of_fexpr] in E49909. rewrite T50655 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E50655 in E49909.
 have V49909:Store.acc (49909%num) store=from_nat 3 3.
 { case:(is_zero (Store.acc (50656%num) store)) in E49909;exact E49909. }
 have N49991:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49991%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 994 right;left;reflexivity)).
 have [T49991 E49991]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (49991%num) _ N49991 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E49991.
 cbn [LoFirrtl.type_of_fexpr] in E49991. rewrite T49909 V49909 in E49991.
 change (Store.acc (49991%num) store=[::false]) in E49991.
 have N49992:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49992%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 1000 right;left;reflexivity)).
 have [T49992 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (49992%num) _ N49992 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T49992. rewrite T49952 in T49992. change (TE.vtyp (49992%num) te=Fuint 7) in T49992.
 have N49995:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49995%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 1001 right;left;reflexivity)).
 have [T49995 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (49995%num) _ N49995 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T49995. rewrite T49992 in T49995. change (TE.vtyp (49995%num) te=Fuint 7) in T49995.
 have N49993:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49993%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 1002 right;left;reflexivity)).
 have [T49993 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (49993%num) _ N49993 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T49993. rewrite T49995 in T49993. change (TE.vtyp (49993%num) te=Fuint 7) in T49993.
 have N49990:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49990%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 1003 right;left;reflexivity)).
 have [T49990 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (49990%num) _ N49990 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T49990. rewrite T49993 T49992 in T49990. change (TE.vtyp (49990%num) te=Fuint 7) in T49990.
 have N49908:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49908%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 995 right;left;reflexivity)).
 have [_ E49908]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (49908%num) _ N49908 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E49908. cbn [LoFirrtl.type_of_fexpr] in E49908.
 rewrite T49990 T49952 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E49991 V49952 in E49908.
 change (Store.acc (49908%num) store=zeros 7) in E49908.
 have Output:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (48462%num) (49908%num) 7
 ltac:(apply DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending;unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 1016 right;left;reflexivity) (field_type view (48462%num) (Fuint 7) ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.fields;do 8 right;left;reflexivity)).
 by rewrite Output E49908.
Qed.
Print Assumptions actual_function0.
Theorem actual_function1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (48345%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_N 64 270532723 ->
 Store.acc (48406%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 7.
Proof.
 move=>Instruction. pose te:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.nodes1 DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.source_nodes1 DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.nodes_pending1.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.frontier1.
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.frontier1. constructor;first exact (conj (field_type view (48345%num) (Fuint 64) ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.fields;do 1 right;left;reflexivity)) Instruction). constructor. }
 have Check49267:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.certificate1 ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.targets1;do 0 right;left;reflexivity).
 have [T49267 E49267]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.frontier1 DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.nodes1 (49267%num) (Fuint 7) (zeros 7) choices phase [::] te store Front Facts Check49267.
 have Check49270:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.certificate1 ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.targets1;do 1 right;left;reflexivity).
 have [T49270 E49270]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.frontier1 DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.nodes1 (49270%num) (Fuint 3) (from_nat 3 3) choices phase [::] te store Front Facts Check49270.
 have N48567:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (48567%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 996 right;left;reflexivity)).
 have [T48567 E48567]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (48567%num) _ N48567 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T48567. rewrite T49267 in T48567. change (TE.vtyp (48567%num) te=Fuint 7) in T48567.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E48567. cbn [LoFirrtl.type_of_fexpr] in E48567. rewrite T49267 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E49267 in E48567.
 have V48567:Store.acc (48567%num) store=zeros 7.
 { case:(is_zero (Store.acc (49268%num) store)) in E48567;exact E48567. }
 have N48523:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (48523%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 997 right;left;reflexivity)).
 have [T48523 E48523]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (48523%num) _ N48523 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T48523. rewrite T49270 in T48523. change (TE.vtyp (48523%num) te=Fuint 3) in T48523.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E48523. cbn [LoFirrtl.type_of_fexpr] in E48523. rewrite T49270 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E49270 in E48523.
 have V48523:Store.acc (48523%num) store=from_nat 3 3.
 { case:(is_zero (Store.acc (49271%num) store)) in E48523;exact E48523. }
 have N48606:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (48606%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 998 right;left;reflexivity)).
 have [T48606 E48606]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (48606%num) _ N48606 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E48606.
 cbn [LoFirrtl.type_of_fexpr] in E48606. rewrite T48523 V48523 in E48606.
 change (Store.acc (48606%num) store=[::false]) in E48606.
 have N48607:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (48607%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 1004 right;left;reflexivity)).
 have [T48607 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (48607%num) _ N48607 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T48607. rewrite T48567 in T48607. change (TE.vtyp (48607%num) te=Fuint 7) in T48607.
 have N48610:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (48610%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 1005 right;left;reflexivity)).
 have [T48610 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (48610%num) _ N48610 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T48610. rewrite T48607 in T48610. change (TE.vtyp (48610%num) te=Fuint 7) in T48610.
 have N48608:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (48608%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 1006 right;left;reflexivity)).
 have [T48608 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (48608%num) _ N48608 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T48608. rewrite T48610 in T48608. change (TE.vtyp (48608%num) te=Fuint 7) in T48608.
 have N48605:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (48605%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 1007 right;left;reflexivity)).
 have [T48605 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (48605%num) _ N48605 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T48605. rewrite T48608 T48607 in T48605. change (TE.vtyp (48605%num) te=Fuint 7) in T48605.
 have N48522:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (48522%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 999 right;left;reflexivity)).
 have [_ E48522]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (48522%num) _ N48522 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E48522. cbn [LoFirrtl.type_of_fexpr] in E48522.
 rewrite T48605 T48567 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E48606 V48567 in E48522.
 change (Store.acc (48522%num) store=zeros 7) in E48522.
 have Output:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (48406%num) (48522%num) 7
 ltac:(apply DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending;unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 1017 right;left;reflexivity) (field_type view (48406%num) (Fuint 7) ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.fields;do 9 right;left;reflexivity)).
 by rewrite Output E48522.
Qed.
Print Assumptions actual_function1.
End DUTSretNormalDecode.
