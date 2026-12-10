From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualSelectedNodeEquations ReferenceMscratchCSRRWISelectionBindings MisaReferenceNextBindings MisaReferenceWriteGate MscratchWDataMath MscratchReadMath MscratchWriteOwnerZero ReferenceMscratchReadTypes NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes TypeFlowCertificates ParameterizedRFTransitionCone LoExpressionFacts.

Module MisaReferenceNext.
Module C:=LoCircuit.LoCircuit.
Module L:=LoFirrtl.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module S:=ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.

Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma instruction_wire_type {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) : TE.vtyp (9773%num) (V.view_types view)=Fuint 32.
Proof.
 destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=S.canonical_wire. unfold S.checked_wire in Check.
 rewrite Run in Check. move/eqP:Check=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run (9773%num) (Fuint 32) Found).
Qed.
Module B:=MisaReferenceNextBindings.MisaReferenceNextBindings.
Module M:=MscratchWDataMath.MscratchWDataMath.
Module R:=MscratchReadMath.MscratchReadMath.
Module Z:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Lemma actual_type64 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) id :
 List.In id B.targets64 -> TE.vtyp id (V.view_types view)=Fuint 64.
Proof.
 pose te:=V.view_types view. pose store:=C.current_values (V.view_state view).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view B.statements B.source_nodes B.pending.
 have Equations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] te store B.statements Facts.
 have Front:TypeFlowCertificates.frontier_type_facts te B.frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,B.frontier.
 constructor; first exact (ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed64 view (14662%num) ltac:(unfold ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets64;do 2 right;left;reflexivity)).
 constructor; first exact (ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (15509%num) ltac:(unfold ReferenceMscratchTypes.ReferenceMscratchTypes.ids;do 68 right;left;reflexivity)).
 constructor; first exact (ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (16439%num) ltac:(unfold ReferenceMscratchTypes.ReferenceMscratchTypes.ids;do 69 right;left;reflexivity)).
 constructor; first exact (ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (17339%num) ltac:(unfold ReferenceMscratchTypes.ReferenceMscratchTypes.ids;do 70 right;left;reflexivity)).
 constructor; first exact (ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (18298%num) ltac:(unfold ReferenceMscratchTypes.ReferenceMscratchTypes.ids;do 71 right;left;reflexivity)).
 constructor; first exact (ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (19224%num) ltac:(unfold ReferenceMscratchTypes.ReferenceMscratchTypes.ids;do 72 right;left;reflexivity)).
 constructor; first exact (ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (20102%num) ltac:(unfold ReferenceMscratchTypes.ReferenceMscratchTypes.ids;do 73 right;left;reflexivity)).
 constructor. }
 exact (TypeFlowCertificates.checked_type_targets_sound B.frontier B.statements B.targets64 (Fuint 64) te Front Equations B.cert64 id).
Qed.
Theorem masked_value {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc (17756%num) (C.current_values (V.view_state view))=
 C.fit (Fuint 64) (Store.acc (17339%num) (C.current_values (V.view_state view))).
Proof.
 pose te:=V.view_types view. pose store:=C.current_values (V.view_state view).
 have Tdata:=actual_type64 view (17339%num) ltac:(unfold B.targets64;do 70 right;left;reflexivity). have Treg:=actual_type64 view (14662%num) ltac:(unfold B.targets64;do 67 right;left;reflexivity).
 have T17762:=actual_type64 view (17762%num) ltac:(unfold B.targets64;do 33 right;left;reflexivity).
 have T17758:=actual_type64 view (17758%num) ltac:(unfold B.targets64;do 37 right;left;reflexivity).
 have T17761:=actual_type64 view (17761%num) ltac:(unfold B.targets64;do 34 right;left;reflexivity).
 have T17759:=actual_type64 view (17759%num) ltac:(unfold B.targets64;do 35 right;left;reflexivity).
 have T17756:=actual_type64 view (17756%num) ltac:(unfold B.targets64;do 38 right;left;reflexivity).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view B.statements B.source_nodes B.pending.
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have N17762:=Get lo_module_0_stmt_48696 ltac:(unfold B.statements;do 33 right;left;reflexivity).
 have [_ E17762]:=P.node_legacy choices phase [::] te store (17762%num) _ N17762 Logic.eq_refl.
 have T17760:=actual_type64 view (17760%num) ltac:(unfold B.targets64;do 36 right;left;reflexivity).
 have N17760:=Get lo_module_0_stmt_48699 ltac:(unfold B.statements;do 36 right;left;reflexivity).
 have [_ E17760]:=P.node_legacy choices phase [::] te store (17760%num) _ N17760 Logic.eq_refl.
 change (Store.acc (17760%num) store=ones 64) in E17760.
 have N17758:=Get lo_module_0_stmt_48700 ltac:(unfold B.statements;do 37 right;left;reflexivity).
 have [_ E17758]:=P.node_legacy choices phase [::] te store (17758%num) _ N17758 Logic.eq_refl.
 have N17761:=Get lo_module_0_stmt_48697 ltac:(unfold B.statements;do 34 right;left;reflexivity).
 have [_ E17761]:=P.node_legacy choices phase [::] te store (17761%num) _ N17761 Logic.eq_refl.
 have N17759:=Get lo_module_0_stmt_48698 ltac:(unfold B.statements;do 35 right;left;reflexivity).
 have [_ E17759]:=P.node_legacy choices phase [::] te store (17759%num) _ N17759 Logic.eq_refl.
 have N17756:=Get lo_module_0_stmt_48701 ltac:(unfold B.statements;do 38 right;left;reflexivity).
 have [_ E17756]:=P.node_legacy choices phase [::] te store (17756%num) _ N17756 Logic.eq_refl.
 change (Store.acc (17762%num) store=ones 64) in E17762.
 cbn [L.type_of_fexpr] in E17758. rewrite Tdata T17760 in E17758.
 rewrite (M.and_value _ _ _ _ Tdata T17760) E17760 R.fit_and_ones in E17758.
 cbn [L.type_of_fexpr] in E17761. rewrite T17762 in E17761.
 rewrite (M.not_value _ _ _ T17762) E17762 invB_ones (P.fit_at_width _ _ (size_zeros 64)) in E17761.
 cbn [L.type_of_fexpr] in E17759. rewrite Treg T17761 in E17759.
 rewrite (M.and_value _ _ _ _ Treg T17761) E17761 in E17759.
 have Zero:is_zero (Store.acc (17759%num) store)=true.
 { rewrite E17759. apply Z.zero_fit. apply Z.zero_and_right. exact (zeros_is_zero 64). }
 have Width:size (Store.acc (17759%num) store)= 64 by rewrite E17759 P.fit_uint_low size_low.
 have Cleared:Store.acc (17759%num) store=zeros 64 by rewrite (is_zero_zeros Zero) Width.
 have W17758:size (Store.acc (17758%num) store)= 64 by rewrite E17758 P.fit_uint_low size_low.
 cbn [L.type_of_fexpr] in E17756. rewrite T17758 T17759 in E17756.
 rewrite (M.or_value _ _ _ _ T17759 T17758) Cleared (M.or_zero_left _ W17758) E17758 P.fit_idempotent in E17756.
 exact E17756.
Qed.
Print Assumptions actual_type64.
Print Assumptions masked_value.
Theorem actual_csrrwi_select {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (9772%num) (C.current_values (V.view_state view)))=false ->
 Store.acc (14936%num) (C.current_values (V.view_state view))=[::true;true;false;false;true;true;true;false;false;false;false;false;true;false;true;true;false;false;false;false;true;false;false;false;false;false;false;false;true;true;false;false] ->
 Store.acc (15513%num) (C.current_values (V.view_state view))=from_nat 12 769 ->
 Store.acc (10205%num) (C.current_values (V.view_state view))=C.fit (Fuint 64) (Store.acc (17339%num) (C.current_values (V.view_state view))).
Proof.
 move=> Valid Instruction Address.
 pose te:=V.view_types view. pose store:=C.current_values (V.view_state view).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view S.statements S.source_nodes S.pending.
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have TypeEquations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] te store S.statements Facts.
 have Front:TypeFlowCertificates.frontier_type_facts te S.frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,S.frontier. constructor; first exact (instruction_wire_type view). constructor. }
 have Types1:=TypeFlowCertificates.checked_type_targets_sound S.frontier S.statements S.targets1 (Fuint 1) te Front TypeEquations S.cert1.
 have T15276:=Types1 (15276%num) ltac:(unfold S.targets1;do 0 right;left;reflexivity).
 have T16207:=Types1 (16207%num) ltac:(unfold S.targets1;do 1 right;left;reflexivity).
 have T17133:=Types1 (17133%num) ltac:(unfold S.targets1;do 2 right;left;reflexivity).
 have T35644:=Types1 (35644%num) ltac:(unfold S.targets1;do 3 right;left;reflexivity).
 have T35643:=Types1 (35643%num) ltac:(unfold S.targets1;do 4 right;left;reflexivity).
 have T35573:=Types1 (35573%num) ltac:(unfold S.targets1;do 5 right;left;reflexivity).
 have T17251:=Types1 (17251%num) ltac:(unfold S.targets1;do 6 right;left;reflexivity).
 have T17630:=Types1 (17630%num) ltac:(unfold S.targets1;do 7 right;left;reflexivity).
 have Types2:=TypeFlowCertificates.checked_type_targets_sound S.frontier S.statements S.targets2 (Fuint 2) te Front TypeEquations S.cert2.
 have T35645:=Types2 (35645%num) ltac:(unfold S.targets2;do 0 right;left;reflexivity).
 have Types32:=TypeFlowCertificates.checked_type_targets_sound S.frontier S.statements S.targets32 (Fuint 32) te Front TypeEquations S.cert32.
 have T41232:=Types32 (41232%num) ltac:(unfold S.targets32;do 0 right;left;reflexivity).
 have T41231:=Types32 (41231%num) ltac:(unfold S.targets32;do 1 right;left;reflexivity).
 have T14936:=Types32 (14936%num) ltac:(unfold S.targets32;do 2 right;left;reflexivity).
 have T40510:=Types32 (40510%num) ltac:(unfold S.targets32;do 3 right;left;reflexivity).
 have T40509:=Types32 (40509%num) ltac:(unfold S.targets32;do 4 right;left;reflexivity).
 have T40508:=Types32 (40508%num) ltac:(unfold S.targets32;do 5 right;left;reflexivity).
 have T9773:=Types32 (9773%num) ltac:(unfold S.targets32;do 6 right;left;reflexivity).
 have T15513:=ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed12 view (15513%num) ltac:(unfold ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets12;do 13 right;left;reflexivity).
 have N40510:=Get lo_module_0_stmt_23790 ltac:(unfold S.statements;do 3 right;left;reflexivity).
 have [Q40510 E40510]:=P.node_legacy choices phase [::] te store (40510%num) _ N40510 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?P.value_ref ?P.value_ref ?P.value_literal ?P.value_literal in E40510.
 cbn [L.type_of_fexpr] in E40510.
 rewrite T14936 in E40510.
 rewrite Instruction in E40510.
 change (Store.acc (40510%num) store=[::true;true;false;false;true;true;true;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) in E40510.
 have N15276:=Get lo_module_0_stmt_23791 ltac:(unfold S.statements;do 4 right;left;reflexivity).
 have [Q15276 E15276]:=P.node_legacy choices phase [::] te store (15276%num) _ N15276 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?P.value_ref ?P.value_ref ?P.value_literal ?P.value_literal in E15276.
 cbn [L.type_of_fexpr] in E15276.
 rewrite T40510 in E15276.
 rewrite E40510 in E15276.
 change (Store.acc (15276%num) store=[::false]) in E15276.
 have N40509:=Get lo_module_0_stmt_23794 ltac:(unfold S.statements;do 5 right;left;reflexivity).
 have [Q40509 E40509]:=P.node_legacy choices phase [::] te store (40509%num) _ N40509 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?P.value_ref ?P.value_ref ?P.value_literal ?P.value_literal in E40509.
 cbn [L.type_of_fexpr] in E40509.
 rewrite T14936 in E40509.
 rewrite Instruction in E40509.
 change (Store.acc (40509%num) store=[::true;true;false;false;true;true;true;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) in E40509.
 have N16207:=Get lo_module_0_stmt_23795 ltac:(unfold S.statements;do 6 right;left;reflexivity).
 have [Q16207 E16207]:=P.node_legacy choices phase [::] te store (16207%num) _ N16207 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?P.value_ref ?P.value_ref ?P.value_literal ?P.value_literal in E16207.
 cbn [L.type_of_fexpr] in E16207.
 rewrite T40509 in E16207.
 rewrite E40509 in E16207.
 change (Store.acc (16207%num) store=[::false]) in E16207.
 have N40508:=Get lo_module_0_stmt_23798 ltac:(unfold S.statements;do 7 right;left;reflexivity).
 have [Q40508 E40508]:=P.node_legacy choices phase [::] te store (40508%num) _ N40508 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?P.value_ref ?P.value_ref ?P.value_literal ?P.value_literal in E40508.
 cbn [L.type_of_fexpr] in E40508.
 rewrite T14936 in E40508.
 rewrite Instruction in E40508.
 change (Store.acc (40508%num) store=[::true;true;false;false;true;true;true;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) in E40508.
 have N17133:=Get lo_module_0_stmt_23799 ltac:(unfold S.statements;do 8 right;left;reflexivity).
 have [Q17133 E17133]:=P.node_legacy choices phase [::] te store (17133%num) _ N17133 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?P.value_ref ?P.value_ref ?P.value_literal ?P.value_literal in E17133.
 cbn [L.type_of_fexpr] in E17133.
 rewrite T40508 in E17133.
 rewrite E40508 in E17133.
 change (Store.acc (17133%num) store=[::true]) in E17133.
 have Gate:=MisaReferenceWriteGate.MisaReferenceWriteGate.csrrwi_write_gate view Address.
 have Writable:=MisaReferenceWriteGate.MisaReferenceWriteGate.writable_address_gate view Address.
 have Facts2:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view B.statements B.source_nodes B.pending.
 have Get2:=proj1 (List.Forall_forall _ _) Facts2.
 have N17757:=Get2 lo_module_0_stmt_48694 ltac:(unfold B.statements;do 39 right;left;reflexivity).
 have [Q17757 E17757]:=P.node_legacy choices phase [::] te store (17757%num) _ N17757 Logic.eq_refl.
 have N17333:=Get2 lo_module_0_stmt_48702 ltac:(unfold B.statements;do 40 right;left;reflexivity).
 have [Q17333 E17333]:=P.node_legacy choices phase [::] te store (17333%num) _ N17333 Logic.eq_refl.
 have N17275:=Get2 lo_module_0_stmt_49148 ltac:(unfold B.statements;do 41 right;left;reflexivity).
 have [Q17275 E17275]:=P.node_legacy choices phase [::] te store (17275%num) _ N17275 Logic.eq_refl.
 have N17181:=Get2 lo_module_0_stmt_49205 ltac:(unfold B.statements;do 42 right;left;reflexivity).
 have [Q17181 E17181]:=P.node_legacy choices phase [::] te store (17181%num) _ N17181 Logic.eq_refl.
 have N16254:=Get2 lo_module_0_stmt_49264 ltac:(unfold B.statements;do 43 right;left;reflexivity).
 have [Q16254 E16254]:=P.node_legacy choices phase [::] te store (16254%num) _ N16254 Logic.eq_refl.
 have N15323:=Get2 lo_module_0_stmt_50183 ltac:(unfold B.statements;do 54 right;left;reflexivity).
 have [Q15323 E15323]:=P.node_legacy choices phase [::] te store (15323%num) _ N15323 Logic.eq_refl.
 have N14663:=Get2 lo_module_0_stmt_51102 ltac:(unfold B.statements;do 65 right;left;reflexivity).
 have [Q14663 E14663]:=P.node_legacy choices phase [::] te store (14663%num) _ N14663 Logic.eq_refl.
 have N14580:=Get2 lo_module_0_stmt_51689 ltac:(unfold B.statements;do 66 right;left;reflexivity).
 have [Q14580 E14580]:=P.node_legacy choices phase [::] te store (14580%num) _ N14580 Logic.eq_refl.
 have N10205:=Get2 lo_module_0_stmt_51750 ltac:(unfold B.statements;do 67 right;left;reflexivity).
 have [Q10205 E10205]:=P.node_legacy choices phase [::] te store (10205%num) _ N10205 Logic.eq_refl.
 have U14580:=actual_type64 view (14580%num) ltac:(unfold B.targets64;do 65 right;left;reflexivity).
 have U14662:=actual_type64 view (14662%num) ltac:(unfold B.targets64;do 67 right;left;reflexivity).
 have U14663:=actual_type64 view (14663%num) ltac:(unfold B.targets64;do 64 right;left;reflexivity).
 have U15323:=actual_type64 view (15323%num) ltac:(unfold B.targets64;do 53 right;left;reflexivity).
 have U15324:=actual_type64 view (15324%num) ltac:(unfold B.targets64;do 63 right;left;reflexivity).
 have U16254:=actual_type64 view (16254%num) ltac:(unfold B.targets64;do 42 right;left;reflexivity).
 have U16255:=actual_type64 view (16255%num) ltac:(unfold B.targets64;do 52 right;left;reflexivity).
 have U17180:=actual_type64 view (17180%num) ltac:(unfold B.targets64;do 32 right;left;reflexivity).
 have U17181:=actual_type64 view (17181%num) ltac:(unfold B.targets64;do 41 right;left;reflexivity).
 have U17275:=actual_type64 view (17275%num) ltac:(unfold B.targets64;do 40 right;left;reflexivity).
 have U17333:=actual_type64 view (17333%num) ltac:(unfold B.targets64;do 39 right;left;reflexivity).
 have U17756:=actual_type64 view (17756%num) ltac:(unfold B.targets64;do 38 right;left;reflexivity).
 rewrite LoExpressionFacts.value_binary !P.value_ref P.value_literal in E17757. cbn [L.type_of_fexpr] in E17757. rewrite T15513 Address in E17757. change (Store.acc (17757%num) store=[::true]) in E17757.
 rewrite P.value_mux !P.value_ref in E17333. cbn [L.type_of_fexpr] in E17333. rewrite U17756 U17180 E17757 /= !zext0 in E17333.
 rewrite P.value_mux !P.value_ref in E17275. cbn [L.type_of_fexpr] in E17275. rewrite U17333 U17180 Gate /= !zext0 in E17275.
 rewrite P.value_mux !P.value_ref in E17181. cbn [L.type_of_fexpr] in E17181. rewrite U17275 U17180 Writable /= !zext0 in E17181.
 rewrite P.value_mux !P.value_ref in E16254. cbn [L.type_of_fexpr] in E16254. rewrite U17181 U17180 E17133 /= !zext0 in E16254.
 rewrite P.value_mux !P.value_ref in E15323. cbn [L.type_of_fexpr] in E15323. rewrite U16255 U16254 E16207 /= !zext0 in E15323.
 rewrite P.value_mux !P.value_ref in E14663. cbn [L.type_of_fexpr] in E14663. rewrite U15324 U15323 E15276 /= !zext0 in E14663.
 rewrite P.value_mux !P.value_ref in E14580. cbn [L.type_of_fexpr] in E14580. rewrite U14663 U14662 Valid /= !zext0 in E14580.
 rewrite P.value_ref in E10205. cbn [L.type_of_fexpr] in E10205. rewrite U14580 in E10205.
 rewrite E14580 E14663 E15323 E16254 E17181 E17275 E17333 (masked_value view) !P.fit_idempotent in E10205. exact E10205.
Qed.
Print Assumptions actual_csrrwi_select.
End MisaReferenceNext.
