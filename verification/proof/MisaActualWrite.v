From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualSelectedNodeEquations MscratchWritePrivilegeBindings MscratchWritePrivilegeSignal MscratchReadWriteAddressSignal MscratchWriteOwnerSignal MscratchWriteOwnerZero MscratchDataTypes MscratchWDataMath MscratchReadMath MisaActualWriteBindings MisaRegisterBindings MisaRegisterStep MisaUpdateExpressions NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes TypeFlowCertificates ParameterizedRFTransitionCone LoExpressionFacts.
Module MisaActualWrite.











Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Theorem common_permission_zero {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) priv :
 List.In priv [::0;1;2] ->
 Store.acc (41960%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 priv ->
 Store.acc (43683%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 12 769 ->
 is_zero (Store.acc (43804%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true.
Proof.
 move=> Class Mode Address.
 pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view.
 pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.source_nodes NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.pending.
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have TypeEquations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] te store NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements Facts.
 have Front:TypeFlowCertificates.frontier_type_facts te NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.frontier. apply List.Forall_cons.
   - exact (MscratchReadWriteAddressSignal.MscratchReadWriteAddressSignal.wire_type view).
   - apply List.Forall_cons; first exact (MscratchWritePrivilegeSignal.MscratchWritePrivilegeSignal.mode_type view). constructor. }
 have Types1:=TypeFlowCertificates.checked_type_targets_sound NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.frontier NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1 (Fuint 1) te Front TypeEquations NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.cert1.
 have Types2:=TypeFlowCertificates.checked_type_targets_sound NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.frontier NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets2 (Fuint 2) te Front TypeEquations NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.cert2.
 have Types12:=TypeFlowCertificates.checked_type_targets_sound NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.frontier NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets12 (Fuint 12) te Front TypeEquations NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.cert12.
 have T43683:=Types12 (43683%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets12;do 0 right;left;reflexivity).
 have T44047:=Types1 (44047%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 0 right;left;reflexivity).
 have T44046:=Types1 (44046%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 1 right;left;reflexivity).
 have T44043:=Types1 (44043%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 2 right;left;reflexivity).
 have T44045:=Types1 (44045%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 3 right;left;reflexivity).
 have T44042:=Types1 (44042%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 4 right;left;reflexivity).
 have T44044:=Types1 (44044%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 5 right;left;reflexivity).
 have T44041:=Types1 (44041%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 6 right;left;reflexivity).
 have T44040:=Types1 (44040%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 7 right;left;reflexivity).
 have T44039:=Types1 (44039%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 8 right;left;reflexivity).
 have T43314:=Types1 (43314%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 9 right;left;reflexivity).
 have T44038:=Types2 (44038%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets2;do 0 right;left;reflexivity).
 have T44028:=Types1 (44028%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 10 right;left;reflexivity).
 have T44037:=Types1 (44037%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 11 right;left;reflexivity).
 have T44036:=Types1 (44036%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 12 right;left;reflexivity).
 have T44035:=Types1 (44035%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 13 right;left;reflexivity).
 have T44034:=Types1 (44034%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 14 right;left;reflexivity).
 have T44031:=Types1 (44031%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 15 right;left;reflexivity).
 have T44033:=Types2 (44033%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets2;do 1 right;left;reflexivity).
 have T44032:=Types1 (44032%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 16 right;left;reflexivity).
 have T44030:=Types1 (44030%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 17 right;left;reflexivity).
 have T44029:=Types1 (44029%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 18 right;left;reflexivity).
 have T44027:=Types1 (44027%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 19 right;left;reflexivity).
 have T43316:=Types1 (43316%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 20 right;left;reflexivity).
 have T44026:=Types1 (44026%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 21 right;left;reflexivity).
 have T43804:=Types1 (43804%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 22 right;left;reflexivity).
 have T43839:=Types1 (43839%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 23 right;left;reflexivity).
 have T43834:=Types1 (43834%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 24 right;left;reflexivity).
 have T41543:=Types1 (41543%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 25 right;left;reflexivity).
 have T41960:=Types2 (41960%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets2;do 2 right;left;reflexivity).
 have N44038:=Get lo_module_0_stmt_19316 ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements;do 11 right;left;reflexivity).
 have [Q44038 E44038]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44038%num) _ N44038 Logic.eq_refl.
 have N44028:=Get lo_module_0_stmt_19317 ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements;do 12 right;left;reflexivity).
 have [Q44028 E44028]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44028%num) _ N44028 Logic.eq_refl.
 have N43316:=Get lo_module_0_stmt_19328 ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements;do 23 right;left;reflexivity).
 have [Q43316 E43316]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43316%num) _ N43316 Logic.eq_refl.
 have N44026:=Get lo_module_0_stmt_19329 ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements;do 24 right;left;reflexivity).
 have [Q44026 E44026]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44026%num) _ N44026 Logic.eq_refl.
 have N43804:=Get lo_module_0_stmt_19330 ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements;do 25 right;left;reflexivity).
 have [Q43804 E43804]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43804%num) _ N43804 Logic.eq_refl.
 change (Store.acc (44038%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 2) (extract 9 8 (Store.acc (43683%num) store))) in E44038.
 rewrite Address in E44038. change (Store.acc (44038%num) store=from_nat 2 3) in E44038.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E44028.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44028. rewrite T41960 T44038 Mode E44038 in E44028.
 rewrite (MscratchWritePrivilegeSignal.MscratchWritePrivilegeSignal.less_than_three priv Class) in E44028.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E43316.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E43316. rewrite T44028 T44027 E44028 in E43316.
 change (Store.acc (43316%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1)
 (orB (zext 0 [::true]) (zext 0 (Store.acc (44027%num) store)))) in E43316.
 rewrite !zext0 MscratchWritePrivilegeSignal.MscratchWritePrivilegeSignal.fit_or_true in E43316.
 rewrite LoExpressionFacts.value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E44026.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44026. rewrite T43316 E43316 in E44026.
 change (Store.acc (44026%num) store=[::false]) in E44026.
 have GuardZero:is_zero (Store.acc (44026%num) store)=true by rewrite E44026.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E43804.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E43804. rewrite T43314 T44026 in E43804.
 have CommonZero:is_zero (Store.acc (43804%num) store)=true.
 { rewrite E43804. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right. exact GuardZero. }
 exact CommonZero.
Qed.
Lemma common_permission_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : TE.vtyp (43804%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.source_nodes NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.pending.
 have Eq:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements Facts.
 have Front:TypeFlowCertificates.frontier_type_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.frontier. constructor.
   - exact (MscratchReadWriteAddressSignal.MscratchReadWriteAddressSignal.wire_type view).
   - constructor; first exact (NutProof.MscratchWritePrivilegeSignal.MscratchWritePrivilegeSignal.mode_type view). constructor. }
 have Types:=TypeFlowCertificates.checked_type_targets_sound NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.frontier NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1 (Fuint 1) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Front Eq NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.cert1.
 exact (Types (43804%num) ltac:(unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.targets1;do 22 right;left;reflexivity)).
Qed.
Lemma register_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : TE.vtyp (41911%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=NutProof.MisaActualWriteBindings.MisaActualWriteBindings.canonical_register. unfold NutProof.MisaActualWriteBindings.MisaActualWriteBindings.checked_register in Check. rewrite Run in Check. move/eqP:Check=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run (41911%num) (Fuint 64) Found).
Qed.
Lemma data_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : TE.vtyp (43706%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. exact (MscratchDataTypes.MscratchDataTypes.field_type view (43706%num) (Fuint 64) ltac:(unfold MscratchDataTypes.MscratchDataTypes.fields;do 6 right;left;reflexivity)). Qed.
Lemma actual_type64 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id NutProof.MisaActualWriteBindings.MisaActualWriteBindings.targets64 -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=> Member.
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.MisaActualWriteBindings.MisaActualWriteBindings.statements NutProof.MisaActualWriteBindings.MisaActualWriteBindings.source_nodes NutProof.MisaActualWriteBindings.MisaActualWriteBindings.pending.
 have Eq:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) NutProof.MisaActualWriteBindings.MisaActualWriteBindings.statements Facts.
 have Front:TypeFlowCertificates.frontier_type_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) NutProof.MisaActualWriteBindings.MisaActualWriteBindings.frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,NutProof.MisaActualWriteBindings.MisaActualWriteBindings.frontier. constructor; first exact (data_type view).
   constructor; first exact (register_type view). constructor; first exact (common_permission_type view). constructor. }
 exact (TypeFlowCertificates.checked_type_targets_sound NutProof.MisaActualWriteBindings.MisaActualWriteBindings.frontier NutProof.MisaActualWriteBindings.MisaActualWriteBindings.statements NutProof.MisaActualWriteBindings.MisaActualWriteBindings.targets64 (Fuint 64) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Front Eq NutProof.MisaActualWriteBindings.MisaActualWriteBindings.cert64 id Member).
Qed.
Theorem masked_value {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (43902%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (43706%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Tdata:=data_type view. have Treg:=register_type view.
 have T43907:=actual_type64 view (43907%num) ltac:(unfold NutProof.MisaActualWriteBindings.MisaActualWriteBindings.targets64;do 1 right;left;reflexivity).
 have T43905:=actual_type64 view (43905%num) ltac:(unfold NutProof.MisaActualWriteBindings.MisaActualWriteBindings.targets64;do 2 right;left;reflexivity).
 have T43906:=actual_type64 view (43906%num) ltac:(unfold NutProof.MisaActualWriteBindings.MisaActualWriteBindings.targets64;do 3 right;left;reflexivity).
 have T43904:=actual_type64 view (43904%num) ltac:(unfold NutProof.MisaActualWriteBindings.MisaActualWriteBindings.targets64;do 4 right;left;reflexivity).
 have T43902:=actual_type64 view (43902%num) ltac:(unfold NutProof.MisaActualWriteBindings.MisaActualWriteBindings.targets64;do 5 right;left;reflexivity).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.MisaActualWriteBindings.MisaActualWriteBindings.statements NutProof.MisaActualWriteBindings.MisaActualWriteBindings.source_nodes NutProof.MisaActualWriteBindings.MisaActualWriteBindings.pending.
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have N43907:=Get lo_module_0_stmt_19074 ltac:(unfold NutProof.MisaActualWriteBindings.MisaActualWriteBindings.statements;do 14 right;left;reflexivity).
 have [_ E43907]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43907%num) _ N43907 Logic.eq_refl.
 have N43905:=Get lo_module_0_stmt_19475 ltac:(unfold NutProof.MisaActualWriteBindings.MisaActualWriteBindings.statements;do 17 right;left;reflexivity).
 have [_ E43905]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43905%num) _ N43905 Logic.eq_refl.
 have N43906:=Get lo_module_0_stmt_19476 ltac:(unfold NutProof.MisaActualWriteBindings.MisaActualWriteBindings.statements;do 18 right;left;reflexivity).
 have [_ E43906]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43906%num) _ N43906 Logic.eq_refl.
 have N43904:=Get lo_module_0_stmt_19477 ltac:(unfold NutProof.MisaActualWriteBindings.MisaActualWriteBindings.statements;do 19 right;left;reflexivity).
 have [_ E43904]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43904%num) _ N43904 Logic.eq_refl.
 have N43902:=Get lo_module_0_stmt_19478 ltac:(unfold NutProof.MisaActualWriteBindings.MisaActualWriteBindings.statements;do 20 right;left;reflexivity).
 have [_ E43902]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43902%num) _ N43902 Logic.eq_refl.
 change (Store.acc (43907%num) store=ones 64) in E43907.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E43905. rewrite Tdata T43907 in E43905.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.and_value _ _ _ _ Tdata T43907) E43907 NutProof.MscratchReadMath.MscratchReadMath.fit_and_ones in E43905.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E43906. rewrite T43907 in E43906.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.not_value _ _ _ T43907) E43907 invB_ones (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in E43906.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E43904. rewrite Treg T43906 in E43904.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.and_value _ _ _ _ Treg T43906) E43906 in E43904.
 have Zero:is_zero (Store.acc (43904%num) store)=true.
 { rewrite E43904. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_and_right. exact (zeros_is_zero 64). }
 have Width:size (Store.acc (43904%num) store)= 64 by rewrite E43904 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Cleared:Store.acc (43904%num) store=zeros 64 by rewrite (is_zero_zeros Zero) Width.
 have W43905:size (Store.acc (43905%num) store)= 64 by rewrite E43905 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E43902. rewrite T43905 T43904 in E43902.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T43905 T43904) Cleared (NutProof.MscratchWDataMath.MscratchWDataMath.or_zero_right _ W43905) E43905 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E43902.
 exact E43902.
Qed.
Theorem actual_update {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (41544%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 Store.acc (41911%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero (Store.acc (43903%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))
 then firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (41911%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))
 else firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (43706%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Reset. pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Treg:=register_type view.
 have T43902:=actual_type64 view (43902%num) ltac:(unfold NutProof.MisaActualWriteBindings.MisaActualWriteBindings.targets64;do 5 right;left;reflexivity).
 have T41985:=actual_type64 view (41985%num) ltac:(unfold NutProof.MisaActualWriteBindings.MisaActualWriteBindings.targets64;do 6 right;left;reflexivity).
 have T41986:=actual_type64 view (41986%num) ltac:(unfold NutProof.MisaActualWriteBindings.MisaActualWriteBindings.targets64;left;reflexivity).
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41985%num) NutProof.MisaUpdateExpressions.MisaUpdateExpressions.write_select ltac:(apply NutProof.MisaActualWriteBindings.MisaActualWriteBindings.pending;unfold NutProof.MisaActualWriteBindings.MisaActualWriteBindings.statements;do 21 right;left;reflexivity).
 have [_ Selected]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (41985%num) NutProof.MisaUpdateExpressions.MisaUpdateExpressions.write_select Node Logic.eq_refl.
 have BodyType:firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr NutProof.MisaUpdateExpressions.MisaUpdateExpressions.write_select te=Fuint 64.
 { cbn [NutProof.MisaUpdateExpressions.MisaUpdateExpressions.write_select lo_module_0_stmt_19479 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]. by rewrite T43902 Treg. }
 rewrite BodyType in Selected.
 rewrite (NutProof.MisaUpdateExpressions.MisaUpdateExpressions.write_select_value store te T43902 Treg) in Selected.
 rewrite MisaRegisterStep.MisaRegisterStep.misa_dut_next.
 unfold MisaRegisterBindings.MisaRegisterBindings.misa_dut_driver_body.
 rewrite (NutProof.MisaUpdateExpressions.MisaUpdateExpressions.reset_select_value store te T41986 T41985) Reset Selected NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 case:(is_zero (Store.acc (43903%num) store)); first reflexivity.
 by rewrite (masked_value view) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem low_mode_hold {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) priv :
 List.In priv [::0;1;2] ->
 Store.acc (41960%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 priv ->
 Store.acc (43683%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 12 769 ->
 is_zero (Store.acc (41544%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 Store.acc (41911%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (41911%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Class Mode Address Reset.
 have Common:=common_permission_zero view priv Class Mode Address.
 have Write:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (43903%num) (43804%num) (43908%num)
 ltac:(apply NutProof.MisaActualWriteBindings.MisaActualWriteBindings.pending;unfold NutProof.MisaActualWriteBindings.MisaActualWriteBindings.statements;do 16 right;left;reflexivity) Common.
 by rewrite (actual_update view Reset) Write.
Qed.
Print Assumptions common_permission_zero.
Print Assumptions masked_value.
Print Assumptions actual_update.
Print Assumptions low_mode_hold.
End MisaActualWrite.
