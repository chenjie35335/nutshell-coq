From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualSelectedNodeEquations ReferenceMscratchCSRRWISelectionBindings ReferenceCSRNopBindings NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes TypeFlowCertificates ParameterizedRFTransitionCone LoExpressionFacts.

Module ReferenceCSRNop.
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
Module B:=ReferenceCSRNopBindings.ReferenceCSRNopBindings.
Lemma decoded_type {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) : TE.vtyp (14936%num) (V.view_types view)=Fuint 32.
Proof.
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
 exact T14936.
Qed.
Theorem actual_nop_guards {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc (14936%num) (C.current_values (V.view_state view))=from_nat 32 19 ->
Store.acc (15276%num) (C.current_values (V.view_state view))=[::false] /\
Store.acc (16207%num) (C.current_values (V.view_state view))=[::false] /\
Store.acc (17133%num) (C.current_values (V.view_state view))=[::false] /\
Store.acc (18066%num) (C.current_values (V.view_state view))=[::false] /\
Store.acc (18992%num) (C.current_values (V.view_state view))=[::false] /\
Store.acc (19917%num) (C.current_values (V.view_state view))=[::false].
Proof.
 move=>Instruction.
 pose te:=V.view_types view. pose store:=C.current_values (V.view_state view).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view B.statements B.source_nodes B.pending.
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have Equations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] te store B.statements Facts.
 have Front:TypeFlowCertificates.frontier_type_facts te B.frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,B.frontier. constructor; first exact (decoded_type view). constructor. }
 have Types:=TypeFlowCertificates.checked_type_targets_sound B.frontier B.statements B.targets32 (Fuint 32) te Front Equations B.cert32.
 have T14936:=decoded_type view.
 have T40510:=Types (40510%num) ltac:(unfold B.targets32;do 0 right;left;reflexivity).
 have T40509:=Types (40509%num) ltac:(unfold B.targets32;do 1 right;left;reflexivity).
 have T40508:=Types (40508%num) ltac:(unfold B.targets32;do 2 right;left;reflexivity).
 have T40507:=Types (40507%num) ltac:(unfold B.targets32;do 3 right;left;reflexivity).
 have T40506:=Types (40506%num) ltac:(unfold B.targets32;do 4 right;left;reflexivity).
 have T40505:=Types (40505%num) ltac:(unfold B.targets32;do 5 right;left;reflexivity).
 have N40510:=Get lo_module_0_stmt_23790 ltac:(unfold B.statements;do 0 right;left;reflexivity).
 have [Q40510 E40510]:=P.node_legacy choices phase [::] te store (40510%num) _ N40510 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?P.value_ref ?P.value_literal in E40510. cbn [L.type_of_fexpr] in E40510.
 rewrite T14936 Instruction in E40510. change (Store.acc (40510%num) store=from_nat 32 19) in E40510.
 have N15276:=Get lo_module_0_stmt_23791 ltac:(unfold B.statements;do 1 right;left;reflexivity).
 have [Q15276 E15276]:=P.node_legacy choices phase [::] te store (15276%num) _ N15276 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?P.value_ref ?P.value_literal in E15276. cbn [L.type_of_fexpr] in E15276.
 rewrite T40510 E40510 in E15276. change (Store.acc (15276%num) store=[::false]) in E15276.
 have N40509:=Get lo_module_0_stmt_23794 ltac:(unfold B.statements;do 2 right;left;reflexivity).
 have [Q40509 E40509]:=P.node_legacy choices phase [::] te store (40509%num) _ N40509 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?P.value_ref ?P.value_literal in E40509. cbn [L.type_of_fexpr] in E40509.
 rewrite T14936 Instruction in E40509. change (Store.acc (40509%num) store=from_nat 32 19) in E40509.
 have N16207:=Get lo_module_0_stmt_23795 ltac:(unfold B.statements;do 3 right;left;reflexivity).
 have [Q16207 E16207]:=P.node_legacy choices phase [::] te store (16207%num) _ N16207 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?P.value_ref ?P.value_literal in E16207. cbn [L.type_of_fexpr] in E16207.
 rewrite T40509 E40509 in E16207. change (Store.acc (16207%num) store=[::false]) in E16207.
 have N40508:=Get lo_module_0_stmt_23798 ltac:(unfold B.statements;do 4 right;left;reflexivity).
 have [Q40508 E40508]:=P.node_legacy choices phase [::] te store (40508%num) _ N40508 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?P.value_ref ?P.value_literal in E40508. cbn [L.type_of_fexpr] in E40508.
 rewrite T14936 Instruction in E40508. change (Store.acc (40508%num) store=from_nat 32 19) in E40508.
 have N17133:=Get lo_module_0_stmt_23799 ltac:(unfold B.statements;do 5 right;left;reflexivity).
 have [Q17133 E17133]:=P.node_legacy choices phase [::] te store (17133%num) _ N17133 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?P.value_ref ?P.value_literal in E17133. cbn [L.type_of_fexpr] in E17133.
 rewrite T40508 E40508 in E17133. change (Store.acc (17133%num) store=[::false]) in E17133.
 have N40507:=Get lo_module_0_stmt_23802 ltac:(unfold B.statements;do 6 right;left;reflexivity).
 have [Q40507 E40507]:=P.node_legacy choices phase [::] te store (40507%num) _ N40507 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?P.value_ref ?P.value_literal in E40507. cbn [L.type_of_fexpr] in E40507.
 rewrite T14936 Instruction in E40507. change (Store.acc (40507%num) store=from_nat 32 19) in E40507.
 have N18066:=Get lo_module_0_stmt_23803 ltac:(unfold B.statements;do 7 right;left;reflexivity).
 have [Q18066 E18066]:=P.node_legacy choices phase [::] te store (18066%num) _ N18066 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?P.value_ref ?P.value_literal in E18066. cbn [L.type_of_fexpr] in E18066.
 rewrite T40507 E40507 in E18066. change (Store.acc (18066%num) store=[::false]) in E18066.
 have N40506:=Get lo_module_0_stmt_23806 ltac:(unfold B.statements;do 8 right;left;reflexivity).
 have [Q40506 E40506]:=P.node_legacy choices phase [::] te store (40506%num) _ N40506 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?P.value_ref ?P.value_literal in E40506. cbn [L.type_of_fexpr] in E40506.
 rewrite T14936 Instruction in E40506. change (Store.acc (40506%num) store=from_nat 32 19) in E40506.
 have N18992:=Get lo_module_0_stmt_23807 ltac:(unfold B.statements;do 9 right;left;reflexivity).
 have [Q18992 E18992]:=P.node_legacy choices phase [::] te store (18992%num) _ N18992 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?P.value_ref ?P.value_literal in E18992. cbn [L.type_of_fexpr] in E18992.
 rewrite T40506 E40506 in E18992. change (Store.acc (18992%num) store=[::false]) in E18992.
 have N40505:=Get lo_module_0_stmt_23810 ltac:(unfold B.statements;do 10 right;left;reflexivity).
 have [Q40505 E40505]:=P.node_legacy choices phase [::] te store (40505%num) _ N40505 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?P.value_ref ?P.value_literal in E40505. cbn [L.type_of_fexpr] in E40505.
 rewrite T14936 Instruction in E40505. change (Store.acc (40505%num) store=from_nat 32 19) in E40505.
 have N19917:=Get lo_module_0_stmt_23811 ltac:(unfold B.statements;do 11 right;left;reflexivity).
 have [Q19917 E19917]:=P.node_legacy choices phase [::] te store (19917%num) _ N19917 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?P.value_ref ?P.value_literal in E19917. cbn [L.type_of_fexpr] in E19917.
 rewrite T40505 E40505 in E19917. change (Store.acc (19917%num) store=[::false]) in E19917.
 repeat split; assumption.
Qed.
Print Assumptions actual_nop_guards.
End ReferenceCSRNop.
