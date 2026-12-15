From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualSelectedNodeEquations MscratchWritePrivilegeBindings MscratchPrivilegeRegisterBindings MscratchReadWriteAddressSignal MscratchWriteOwnerSignal MscratchWriteOwnerZero NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes TypeFlowCertificates ParameterizedRFTransitionCone LoExpressionFacts.
Module MscratchWritePrivilegeSignal.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma mode_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : TE.vtyp (41960%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof.
 destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.canonical_type.
 unfold MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.checked_type in Check.
 rewrite Run in Check. move/eqP:Check=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run (41960%num) (Fuint 2) Found).
Qed.
Lemma less_than_three priv : List.In priv [::0;1;2] ->
 firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Blt) (Fuint 2) (Fuint 2) (from_nat 2 priv) (from_nat 2 3))=[::true].
Proof. cbn [List.In]. move=>[E|[E|[E|False]]]; try contradiction; subst priv; vm_compute; reflexivity. Qed.
Lemma fit_or_true word : firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (orB [::true] word)=[::true].
Proof.
 case:word=>[|b bs]; first reflexivity.
 rewrite /orB /lift0 lift_cons.
 unfold firrtl.LoCircuit.LoCircuit.fit. cbn [sizeof_fgtyp].
 by rewrite /= /zext /= take0.
Qed.
Theorem low_mode_blocks {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) priv :
 List.In priv [::0;1;2] ->
 Store.acc (41960%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 priv ->
 is_zero (Store.acc (43834%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true.
Proof.
 move=> Class Mode.
 case Active:(is_zero (Store.acc (43834%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))); first reflexivity.
 have Address:=MscratchReadWriteAddressSignal.MscratchReadWriteAddressSignal.write_address view Active.
 pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view.
 pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.source_nodes NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.pending.
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have TypeEquations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] te store NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements Facts.
 have Front:TypeFlowCertificates.frontier_type_facts te NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.frontier. apply List.Forall_cons.
   - exact (MscratchReadWriteAddressSignal.MscratchReadWriteAddressSignal.wire_type view).
   - apply List.Forall_cons; first exact (mode_type view). constructor. }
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
 rewrite (less_than_three priv Class) in E44028.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E43316.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E43316. rewrite T44028 T44027 E44028 in E43316.
 change (Store.acc (43316%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1)
 (orB (zext 0 [::true]) (zext 0 (Store.acc (44027%num) store)))) in E43316.
 rewrite !zext0 fit_or_true in E43316.
 rewrite LoExpressionFacts.value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E44026.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44026. rewrite T43316 E43316 in E44026.
 change (Store.acc (44026%num) store=[::false]) in E44026.
 have GuardZero:is_zero (Store.acc (44026%num) store)=true by rewrite E44026.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E43804.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E43804. rewrite T43314 T44026 in E43804.
 have CommonZero:is_zero (Store.acc (43804%num) store)=true.
 { rewrite E43804. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right. exact GuardZero. }
 have WriteZero:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view
 (43834%num) (43804%num) (43839%num)
 ltac:(apply NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.pending;unfold NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements;do 27 right;left;reflexivity) CommonZero.
 by rewrite WriteZero in Active.
Qed.
Print Assumptions low_mode_blocks.
End MscratchWritePrivilegeSignal.
