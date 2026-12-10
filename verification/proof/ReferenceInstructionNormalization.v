From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualSelectedNodeEquations ActualRegisterLane ReferenceInstructionNormalizationBindings NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes TypeFlowCertificates ParameterizedRFTransitionCone LoExpressionFacts UIntRuntimeNormalization.

Module ReferenceInstructionNormalization.
Module C:=LoCircuit.LoCircuit.
Module L:=LoFirrtl.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=ReferenceInstructionNormalizationBindings.ReferenceInstructionNormalizationBindings.
Module U:=UIntRuntimeNormalization.UIntRuntimeNormalization.

Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Definition translation_active (store:Store.t) : bool :=
 (extract 63 60 (Store.acc (14638%num) store)==[::false;false;false;true]) &&
 (Store.acc (14667%num) store!=[::true;true]).
Definition blocked (store:Store.t) : bool :=
 translation_active store && is_zero (Store.acc (34931%num) store).
Lemma wire_type {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) id typ :
 List.In (id,typ) B.wires -> TE.vtyp id (V.view_types view)=typ.
Proof.
 move=> Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=B.canonical_wires. unfold B.checked_wires in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Theorem actual_decode {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 let store:=C.current_values (V.view_state view) in
 Store.acc (14936%num) store=
 if is_zero (Store.acc (9772%num) store) then zeros 32
 else if blocked store then from_nat 32 19 else Store.acc (9773%num) store.
Proof.
 cbn zeta. pose te:=V.view_types view. pose store:=C.current_values (V.view_state view).
 have T9773:=wire_type view (9773%num) (Fuint 32) ltac:(unfold B.wires;left;reflexivity).
 have T9626:=wire_type view (9626%num) (Fuint 2) ltac:(unfold B.wires;right;left;reflexivity).
 have T9650:=wire_type view (9650%num) (Fuint 64) ltac:(unfold B.wires;right;right;left;reflexivity).
 have Raw:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (9773%num) (8901%num) 32
 ltac:(apply B.pending;unfold B.statements;do 14 right;left;reflexivity) T9773.
 have Wraw:size (Store.acc (9773%num) store)= 32 by rewrite Raw P.fit_uint_low size_low.
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view B.nodes B.source_nodes B.nodes_pending.
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have TypeEquations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] te store B.nodes Facts.
 have Front:TypeFlowCertificates.frontier_type_facts te B.frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,B.frontier,B.wires. constructor; first exact T9773. constructor; first exact T9626. constructor; first exact T9650. constructor. }
 have Types1:=TypeFlowCertificates.checked_type_targets_sound B.frontier B.nodes B.targets1 (Fuint 1) te Front TypeEquations B.cert1.
 have T41360:=Types1 (41360%num) ltac:(unfold B.targets1;do 0 right;left;reflexivity).
 have T41359:=Types1 (41359%num) ltac:(unfold B.targets1;do 1 right;left;reflexivity).
 have T34920:=Types1 (34920%num) ltac:(unfold B.targets1;do 2 right;left;reflexivity).
 have T41235:=Types1 (41235%num) ltac:(unfold B.targets1;do 3 right;left;reflexivity).
 have T41234:=Types1 (41234%num) ltac:(unfold B.targets1;do 4 right;left;reflexivity).
 have T41233:=Types1 (41233%num) ltac:(unfold B.targets1;do 5 right;left;reflexivity).
 have Types2:=TypeFlowCertificates.checked_type_targets_sound B.frontier B.nodes B.targets2 (Fuint 2) te Front TypeEquations B.cert2.
 have T14667:=Types2 (14667%num) ltac:(unfold B.targets2;do 0 right;left;reflexivity).
 have Types4:=TypeFlowCertificates.checked_type_targets_sound B.frontier B.nodes B.targets4 (Fuint 4) te Front TypeEquations B.cert4.
 have T41362:=Types4 (41362%num) ltac:(unfold B.targets4;do 0 right;left;reflexivity).
 have T41361:=Types4 (41361%num) ltac:(unfold B.targets4;do 1 right;left;reflexivity).
 have Types32:=TypeFlowCertificates.checked_type_targets_sound B.frontier B.nodes B.targets32 (Fuint 32) te Front TypeEquations B.cert32.
 have T41232:=Types32 (41232%num) ltac:(unfold B.targets32;do 0 right;left;reflexivity).
 have T41231:=Types32 (41231%num) ltac:(unfold B.targets32;do 1 right;left;reflexivity).
 have T14936:=Types32 (14936%num) ltac:(unfold B.targets32;do 2 right;left;reflexivity).
 have Types64:=TypeFlowCertificates.checked_type_targets_sound B.frontier B.nodes B.targets64 (Fuint 64) te Front TypeEquations B.cert64.
 have T14638:=Types64 (14638%num) ltac:(unfold B.targets64;do 0 right;left;reflexivity).
 have T35012:=Types64 (35012%num) ltac:(unfold B.targets64;do 1 right;left;reflexivity).
 have N14638:=Get lo_module_0_stmt_22791 ltac:(unfold B.nodes;do 0 right;left;reflexivity).
 have [Q14638 E14638]:=P.node_legacy choices phase [::] te store (14638%num) _ N14638 Logic.eq_refl.
 have N35012:=Get lo_module_0_stmt_22792 ltac:(unfold B.nodes;do 1 right;left;reflexivity).
 have [Q35012 E35012]:=P.node_legacy choices phase [::] te store (35012%num) _ N35012 Logic.eq_refl.
 have N41362:=Get lo_module_0_stmt_22793 ltac:(unfold B.nodes;do 2 right;left;reflexivity).
 have [Q41362 E41362]:=P.node_legacy choices phase [::] te store (41362%num) _ N41362 Logic.eq_refl.
 have N41361:=Get lo_module_0_stmt_22794 ltac:(unfold B.nodes;do 3 right;left;reflexivity).
 have [Q41361 E41361]:=P.node_legacy choices phase [::] te store (41361%num) _ N41361 Logic.eq_refl.
 have N41360:=Get lo_module_0_stmt_22795 ltac:(unfold B.nodes;do 4 right;left;reflexivity).
 have [Q41360 E41360]:=P.node_legacy choices phase [::] te store (41360%num) _ N41360 Logic.eq_refl.
 have N14667:=Get lo_module_0_stmt_22796 ltac:(unfold B.nodes;do 5 right;left;reflexivity).
 have [Q14667 E14667]:=P.node_legacy choices phase [::] te store (14667%num) _ N14667 Logic.eq_refl.
 have N41359:=Get lo_module_0_stmt_22797 ltac:(unfold B.nodes;do 6 right;left;reflexivity).
 have [Q41359 E41359]:=P.node_legacy choices phase [::] te store (41359%num) _ N41359 Logic.eq_refl.
 have N34920:=Get lo_module_0_stmt_22798 ltac:(unfold B.nodes;do 7 right;left;reflexivity).
 have [Q34920 E34920]:=P.node_legacy choices phase [::] te store (34920%num) _ N34920 Logic.eq_refl.
 have N41235:=Get lo_module_0_stmt_22944 ltac:(unfold B.nodes;do 8 right;left;reflexivity).
 have [Q41235 E41235]:=P.node_legacy choices phase [::] te store (41235%num) _ N41235 Logic.eq_refl.
 have N41234:=Get lo_module_0_stmt_22945 ltac:(unfold B.nodes;do 9 right;left;reflexivity).
 have [Q41234 E41234]:=P.node_legacy choices phase [::] te store (41234%num) _ N41234 Logic.eq_refl.
 have N41233:=Get lo_module_0_stmt_22946 ltac:(unfold B.nodes;do 10 right;left;reflexivity).
 have [Q41233 E41233]:=P.node_legacy choices phase [::] te store (41233%num) _ N41233 Logic.eq_refl.
 have N41232:=Get lo_module_0_stmt_22947 ltac:(unfold B.nodes;do 11 right;left;reflexivity).
 have [Q41232 E41232]:=P.node_legacy choices phase [::] te store (41232%num) _ N41232 Logic.eq_refl.
 have N41231:=Get lo_module_0_stmt_22948 ltac:(unfold B.nodes;do 12 right;left;reflexivity).
 have [Q41231 E41231]:=P.node_legacy choices phase [::] te store (41231%num) _ N41231 Logic.eq_refl.
 have N14936:=Get lo_module_0_stmt_22949 ltac:(unfold B.nodes;do 13 right;left;reflexivity).
 have [Q14936 E14936]:=P.node_legacy choices phase [::] te store (14936%num) _ N14936 Logic.eq_refl.
 change (Store.acc (14638%num) store=C.fit (TE.vtyp (9650%num) te) (Store.acc (9650%num) store)) in E14638.
 rewrite T9650 in E14638.
 have W14638:size (Store.acc (14638%num) store)= 64 by rewrite E14638 P.fit_uint_low size_low.
 change (Store.acc (35012%num) store=C.fit (TE.vtyp (14638%num) te) (Store.acc (14638%num) store)) in E35012.
 rewrite T14638 (P.fit_at_width _ _ W14638) in E35012.
 change (Store.acc (41362%num) store=C.fit (Fuint 4) (extract 63 60 (Store.acc (35012%num) store))) in E41362.
 rewrite E35012 P.fit_at_width in E41362; last exact (size_extract 63 60 _).
 change (Store.acc (41361%num) store=C.fit (TE.vtyp (41362%num) te) (Store.acc (41362%num) store)) in E41361.
 rewrite T41362 E41362 P.fit_at_width in E41361; last exact (size_extract 63 60 _).
 rewrite LoExpressionFacts.value_binary !P.value_ref P.value_literal in E41360.
 cbn [L.type_of_fexpr] in E41360. rewrite T41361 E41361 in E41360.
 change (Store.acc (41360%num) store=C.fit (Fuint 1) (L.ebinop_op (Bcomp Beq) (Fuint 4) (Fuint 4)
 (extract 63 60 (Store.acc (14638%num) store)) [::false;false;false;true])) in E41360.
 rewrite (U.uint_equal 4 (extract 63 60 (Store.acc (14638%num) store)) [::false;false;false;true] (size_extract 63 60 _) Logic.eq_refl) U.fit_bit in E41360.
 change (Store.acc (14667%num) store=C.fit (TE.vtyp (9626%num) te) (Store.acc (9626%num) store)) in E14667.
 rewrite T9626 in E14667.
 have W14667:size (Store.acc (14667%num) store)= 2 by rewrite E14667 P.fit_uint_low size_low.
 rewrite LoExpressionFacts.value_binary !P.value_ref P.value_literal in E41359.
 cbn [L.type_of_fexpr] in E41359. rewrite T14667 in E41359.
 change (Store.acc (41359%num) store=C.fit (Fuint 1) (L.ebinop_op (Bcomp Blt) (Fuint 2) (Fuint 2)
 (Store.acc (14667%num) store) [::true;true])) in E41359.
 rewrite (U.below_machine _ W14667) U.fit_bit in E41359.
 rewrite LoExpressionFacts.value_binary !P.value_ref in E34920.
 cbn [L.type_of_fexpr] in E34920. rewrite T41360 T41359 E41360 E41359 in E34920.
 change (Store.acc (34920%num) store=[::translation_active store]) in E34920.
 rewrite P.value_mux !P.value_ref !P.value_literal in E41235.
 have SourceGate:Store.acc (41235%num) store=[::~~is_zero (Store.acc (34931%num) store)].
 { rewrite E41235. by case:(is_zero (Store.acc (34931%num) store)). }
 rewrite P.value_mux !P.value_ref P.value_literal in E41234.
 cbn [L.type_of_fexpr] in E41234. rewrite T41235 !zext0 E34920 SourceGate in E41234.
 have Gate:Store.acc (41234%num) store=[::~~blocked store].
 { rewrite E41234 /blocked. by case:(translation_active store);case:(is_zero (Store.acc (34931%num) store)). }
 change (Store.acc (41233%num) store=C.fit (TE.vtyp (41234%num) te) (Store.acc (41234%num) store)) in E41233.
 rewrite T41234 Gate U.fit_bit in E41233.
 rewrite P.value_mux !P.value_ref P.value_literal in E41232.
 cbn [L.type_of_fexpr] in E41232. rewrite T9773 E41233 zext0 in E41232.
 have Decode:Store.acc (41232%num) store=if blocked store then from_nat 32 19 else Store.acc (9773%num) store.
 { rewrite E41232. case:(blocked store); first reflexivity. exact (P.fit_at_width _ _ Wraw). }
 have Wdecode:size (Store.acc (41232%num) store)= 32.
 { rewrite Decode. case:(blocked store); first exact (size_from_nat 32 19). exact Wraw. }
 rewrite P.value_mux !P.value_ref P.value_literal in E41231.
 cbn [L.type_of_fexpr] in E41231. rewrite T41232 zext0 in E41231.
 have Decoded:Store.acc (41231%num) store=if is_zero (Store.acc (9772%num) store) then zeros 32 else Store.acc (41232%num) store.
 { rewrite E41231. case:(is_zero (Store.acc (9772%num) store)); first reflexivity. exact (P.fit_at_width _ _ Wdecode). }
 change (Store.acc (14936%num) store=C.fit (TE.vtyp (41231%num) te) (Store.acc (41231%num) store)) in E14936.
 rewrite T41231 Decoded in E14936.
 have Wdecoded:size (if is_zero (Store.acc (9772%num) store) then zeros 32 else Store.acc (41232%num) store)= 32.
 { case:(is_zero (Store.acc (9772%num) store)); first exact (size_zeros 32). exact Wdecode. }
 rewrite (P.fit_at_width _ _ Wdecoded) in E14936.
 rewrite E14936. case:(is_zero (Store.acc (9772%num) store)); first reflexivity. exact Decode.
Qed.
Print Assumptions actual_decode.
End ReferenceInstructionNormalization.
