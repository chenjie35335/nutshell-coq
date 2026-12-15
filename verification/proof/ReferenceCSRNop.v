From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualSelectedNodeEquations ReferenceMscratchCSRRWISelectionBindings ReferenceCSRNopBindings NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes TypeFlowCertificates ParameterizedRFTransitionCone LoExpressionFacts.

Module ReferenceCSRNop.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma instruction_wire_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : TE.vtyp (9773%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
Proof.
 destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.canonical_wire. unfold NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.checked_wire in Check.
 rewrite Run in Check. move/eqP:Check=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run (9773%num) (Fuint 32) Found).
Qed.

Lemma decoded_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : TE.vtyp (14936%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
Proof.
 pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.statements NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.source_nodes NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.pending.
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have TypeEquations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] te store NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.statements Facts.
 have Front:TypeFlowCertificates.frontier_type_facts te NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.frontier. constructor; first exact (instruction_wire_type view). constructor. }
 have Types1:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.frontier NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.statements NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.targets1 (Fuint 1) te Front TypeEquations NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.cert1.
 have T15276:=Types1 (15276%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.targets1;do 0 right;left;reflexivity).
 have T16207:=Types1 (16207%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.targets1;do 1 right;left;reflexivity).
 have T17133:=Types1 (17133%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.targets1;do 2 right;left;reflexivity).
 have T35644:=Types1 (35644%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.targets1;do 3 right;left;reflexivity).
 have T35643:=Types1 (35643%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.targets1;do 4 right;left;reflexivity).
 have T35573:=Types1 (35573%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.targets1;do 5 right;left;reflexivity).
 have T17251:=Types1 (17251%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.targets1;do 6 right;left;reflexivity).
 have T17630:=Types1 (17630%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.targets1;do 7 right;left;reflexivity).
 have Types2:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.frontier NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.statements NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.targets2 (Fuint 2) te Front TypeEquations NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.cert2.
 have T35645:=Types2 (35645%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.targets2;do 0 right;left;reflexivity).
 have Types32:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.frontier NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.statements NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.targets32 (Fuint 32) te Front TypeEquations NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.cert32.
 have T41232:=Types32 (41232%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.targets32;do 0 right;left;reflexivity).
 have T41231:=Types32 (41231%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.targets32;do 1 right;left;reflexivity).
 have T14936:=Types32 (14936%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.targets32;do 2 right;left;reflexivity).
 exact T14936.
Qed.
Theorem actual_nop_guards {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (14936%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 32 19 ->
Store.acc (15276%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
Store.acc (16207%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
Store.acc (17133%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
Store.acc (18066%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
Store.acc (18992%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
Store.acc (19917%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=>Instruction.
 pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.source_nodes NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.pending.
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have Equations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] te store NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements Facts.
 have Front:TypeFlowCertificates.frontier_type_facts te NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.frontier. constructor; first exact (decoded_type view). constructor. }
 have Types:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.frontier NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.targets32 (Fuint 32) te Front Equations NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.cert32.
 have T14936:=decoded_type view.
 have T40510:=Types (40510%num) ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.targets32;do 0 right;left;reflexivity).
 have T40509:=Types (40509%num) ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.targets32;do 1 right;left;reflexivity).
 have T40508:=Types (40508%num) ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.targets32;do 2 right;left;reflexivity).
 have T40507:=Types (40507%num) ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.targets32;do 3 right;left;reflexivity).
 have T40506:=Types (40506%num) ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.targets32;do 4 right;left;reflexivity).
 have T40505:=Types (40505%num) ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.targets32;do 5 right;left;reflexivity).
 have N40510:=Get lo_module_0_stmt_23790 ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 0 right;left;reflexivity).
 have [Q40510 E40510]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40510%num) _ N40510 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40510. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40510.
 rewrite T14936 Instruction in E40510. change (Store.acc (40510%num) store=from_nat 32 19) in E40510.
 have N15276:=Get lo_module_0_stmt_23791 ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 1 right;left;reflexivity).
 have [Q15276 E15276]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (15276%num) _ N15276 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E15276. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E15276.
 rewrite T40510 E40510 in E15276. change (Store.acc (15276%num) store=[::false]) in E15276.
 have N40509:=Get lo_module_0_stmt_23794 ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 2 right;left;reflexivity).
 have [Q40509 E40509]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40509%num) _ N40509 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40509. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40509.
 rewrite T14936 Instruction in E40509. change (Store.acc (40509%num) store=from_nat 32 19) in E40509.
 have N16207:=Get lo_module_0_stmt_23795 ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 3 right;left;reflexivity).
 have [Q16207 E16207]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (16207%num) _ N16207 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E16207. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E16207.
 rewrite T40509 E40509 in E16207. change (Store.acc (16207%num) store=[::false]) in E16207.
 have N40508:=Get lo_module_0_stmt_23798 ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 4 right;left;reflexivity).
 have [Q40508 E40508]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40508%num) _ N40508 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40508. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40508.
 rewrite T14936 Instruction in E40508. change (Store.acc (40508%num) store=from_nat 32 19) in E40508.
 have N17133:=Get lo_module_0_stmt_23799 ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 5 right;left;reflexivity).
 have [Q17133 E17133]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (17133%num) _ N17133 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E17133. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17133.
 rewrite T40508 E40508 in E17133. change (Store.acc (17133%num) store=[::false]) in E17133.
 have N40507:=Get lo_module_0_stmt_23802 ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 6 right;left;reflexivity).
 have [Q40507 E40507]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40507%num) _ N40507 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40507. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40507.
 rewrite T14936 Instruction in E40507. change (Store.acc (40507%num) store=from_nat 32 19) in E40507.
 have N18066:=Get lo_module_0_stmt_23803 ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 7 right;left;reflexivity).
 have [Q18066 E18066]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (18066%num) _ N18066 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E18066. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E18066.
 rewrite T40507 E40507 in E18066. change (Store.acc (18066%num) store=[::false]) in E18066.
 have N40506:=Get lo_module_0_stmt_23806 ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 8 right;left;reflexivity).
 have [Q40506 E40506]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40506%num) _ N40506 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40506. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40506.
 rewrite T14936 Instruction in E40506. change (Store.acc (40506%num) store=from_nat 32 19) in E40506.
 have N18992:=Get lo_module_0_stmt_23807 ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 9 right;left;reflexivity).
 have [Q18992 E18992]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (18992%num) _ N18992 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E18992. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E18992.
 rewrite T40506 E40506 in E18992. change (Store.acc (18992%num) store=[::false]) in E18992.
 have N40505:=Get lo_module_0_stmt_23810 ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 10 right;left;reflexivity).
 have [Q40505 E40505]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40505%num) _ N40505 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40505. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40505.
 rewrite T14936 Instruction in E40505. change (Store.acc (40505%num) store=from_nat 32 19) in E40505.
 have N19917:=Get lo_module_0_stmt_23811 ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 11 right;left;reflexivity).
 have [Q19917 E19917]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (19917%num) _ N19917 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E19917. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E19917.
 rewrite T40505 E40505 in E19917. change (Store.acc (19917%num) store=[::false]) in E19917.
 repeat split; assumption.
Qed.
Print Assumptions actual_nop_guards.
End ReferenceCSRNop.
