From Coq Require Import List ZArith PArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryRequestPipelineReturnBindings DUTMemoryRequestPipelineReturnTypes DUTMemoryRequestPipelineReturnBooleanModel ActualRegisterLane ParameterizedRFTransitionCone MemoryQueueStateCarry.
From NutProof Require DUTMemoryRequestPipelineReturnValueBase.
Module DUTMemoryRequestPipelineReturnFields1.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem field_3604 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 3604%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3604_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3604_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.connection_one view 3604%positive ((@Eref VarOrder.T (76%num))) (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3604 view)(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 204 (erefl true))).
Qed.
Theorem field_5210 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 3604%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3604_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5210%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5210_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S3604.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5210%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (3604%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 1(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5210%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (3604%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5210 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3604 view) S3604 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5210_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3604_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5440 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5440%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5440_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5440_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5440%positive ((@Eprim_unop VarOrder.T Uorr (@Eref VarOrder.T (5425%num))))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5440 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5440%num((@Eprim_unop VarOrder.T Uorr (@Eref VarOrder.T (5425%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 2(erefl true)))).
Qed.
Theorem field_5388 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5388_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5388_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5388%positive ((@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (5389%num))))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5388 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5388%num((@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (5389%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 4(erefl true)))).
Qed.
Theorem field_4909 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5388_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 4909%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4909_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5388.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4909%num((@Eref VarOrder.T (5388%num)))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 5(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4909%num((@Eref VarOrder.T (5388%num)))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4909 view)in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5388 view) S5388 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4909_0.
 reflexivity.
Qed.
Theorem field_5384 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 4909%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4909_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5384%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5384_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S4909.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5384%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4909%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 6(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5384%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4909%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5384 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4909 view) S4909 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5384_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4909_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5387 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5387%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5387_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5387_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5387%positive ((@Eprim_unop VarOrder.T (Uextr 7 7) (@Eref VarOrder.T (5389%num))))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5387 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5387%num((@Eprim_unop VarOrder.T (Uextr 7 7) (@Eref VarOrder.T (5389%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 7(erefl true)))).
Qed.
Theorem field_4910 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5387%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5387_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 4910%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4910_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5387.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4910%num((@Eref VarOrder.T (5387%num)))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 8(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4910%num((@Eref VarOrder.T (5387%num)))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4910 view)in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5387 view) S5387 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4910_0.
 reflexivity.
Qed.
Theorem field_5386 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 4910%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4910_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5386%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5386_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S4910.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5386%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4910%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 9(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5386%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4910%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5386 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4910 view) S4910 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5386_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4910_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5385 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5385%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5385_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5385_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5385%positive ((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (3619%num))))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5385 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5385%num((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (3619%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 10(erefl true)))).
Qed.
Theorem field_5383 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5386%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5386_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5385%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5385_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5383%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5383_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5386 S5385.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5383%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5386%num)) (@Eref VarOrder.T (5385%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 11(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5383%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5386%num)) (@Eref VarOrder.T (5385%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5383 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5386 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5385 view) S5386 S5385 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5383_0.
 reflexivity.
Qed.
Theorem field_5382 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5384%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5384_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5383%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5383_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5382%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5382_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5384 S5383.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5382%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5384%num)) (@Eref VarOrder.T (5383%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 12(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5382%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5384%num)) (@Eref VarOrder.T (5383%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5382 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5384 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5383 view) S5384 S5383 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5382_0.
 reflexivity.
Qed.
Theorem field_5381 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5382%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5382_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5381%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5381_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S4936 S5382.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5381%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (4936%num)) (@Eref VarOrder.T (5382%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 13(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5381%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (4936%num)) (@Eref VarOrder.T (5382%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5381 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4936 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5382 view) S4936 S5382 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5381_0.
 reflexivity.
Qed.
Theorem field_4935 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 4935%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4935_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4935%num((@Econst VarOrder.T (Fuint 1) [:: false]))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 14(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4935%num((@Econst VarOrder.T (Fuint 1) [:: false]))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4935 view)in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4935_0.
 reflexivity.
Qed.
Theorem field_5380 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 4935%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4935_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5380%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5380_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S4935.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5380%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4935%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 15(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5380%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4935%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5380 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4935 view) S4935 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5380_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4935_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5243 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5381%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5381_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5380%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5380_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5243_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5381 S5380.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5243%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5381%num)) (@Eref VarOrder.T (5380%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 16(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5243%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5381%num)) (@Eref VarOrder.T (5380%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5243 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5381 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5380 view) S5381 S5380 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5243_0.
 reflexivity.
Qed.
Theorem field_5378 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5378%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5378_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5378_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5378%positive ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (3601%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5378 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5378%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (3601%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 17(erefl true)))).
Qed.
Theorem field_5379 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5379%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5379_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5379_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5379%positive ((@Eprim_unop VarOrder.T (Uextr 4 4) (@Eref VarOrder.T (5389%num))))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5379 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5379%num((@Eprim_unop VarOrder.T (Uextr 4 4) (@Eref VarOrder.T (5389%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 18(erefl true)))).
Qed.
Theorem field_4911 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5379%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5379_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 4911%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4911_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5379.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4911%num((@Eref VarOrder.T (5379%num)))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 19(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4911%num((@Eref VarOrder.T (5379%num)))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4911 view)in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5379 view) S5379 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4911_0.
 reflexivity.
Qed.
Theorem field_5377 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 4911%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4911_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5377%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5377_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S4911.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5377%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4911%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 20(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5377%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4911%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5377 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4911 view) S4911 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5377_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4911_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5376 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5378%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5378_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5377%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5377_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5376%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5376_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5378 S5377.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5376%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5378%num)) (@Eref VarOrder.T (5377%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 21(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5376%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5378%num)) (@Eref VarOrder.T (5377%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5376 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5378 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5377 view) S5378 S5377 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5376_0.
 reflexivity.
Qed.
Theorem field_5375 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5376%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5376_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5375%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5375_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5376.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5375%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5376%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 22(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5375%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5376%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5375 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5376 view) S5376 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5375_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5376_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5369 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5375%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5375_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5369%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5369_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S4936 S5375.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5369%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (4936%num)) (@Eref VarOrder.T (5375%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 23(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5369%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (4936%num)) (@Eref VarOrder.T (5375%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5369 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4936 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5375 view) S4936 S5375 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5369_0.
 reflexivity.
Qed.
Theorem field_5374 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5374%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5374_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5374_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5374%positive ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (3601%num)) (@Econst VarOrder.T (Fuint 1) [:: true])))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5374 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5374%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (3601%num)) (@Econst VarOrder.T (Fuint 1) [:: true])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 24(erefl true)))).
Qed.
Theorem field_5372 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5374%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5374_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 4911%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4911_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5372%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5372_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5374 S4911.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5372%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5374%num)) (@Eref VarOrder.T (4911%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 25(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5372%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5374%num)) (@Eref VarOrder.T (4911%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5372 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5374 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4911 view) S5374 S4911 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5372_0.
 reflexivity.
Qed.
Theorem field_3600 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 3600%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3600_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3600_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.connection_one view 3600%positive ((@Eref VarOrder.T (73%num))) (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3600 view)(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 206 (erefl true))).
Qed.
Theorem field_5373 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 3600%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3600_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5373%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5373_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S3600.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5373%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (3600%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 26(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5373%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (3600%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5373 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3600 view) S3600 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5373_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3600_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5371 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5373%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5373_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5371%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5371_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5373.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5371%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5373%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 27(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5371%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5373%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5371 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5373 view) S5373 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5371_0.
 reflexivity.
Qed.
Theorem field_5370 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5372%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5372_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5371%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5371_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5370%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5370_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5372 S5371.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5370%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5372%num)) (@Eref VarOrder.T (5371%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 28(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5370%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5372%num)) (@Eref VarOrder.T (5371%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5370 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5372 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5371 view) S5372 S5371 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5370_0.
 reflexivity.
Qed.
Theorem field_5368 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5370%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5370_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5368%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5368_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5370.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5368%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5370%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 29(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5368%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5370%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5368 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5370 view) S5370 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5368_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5370_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Print Assumptions field_5368.
End DUTMemoryRequestPipelineReturnFields1.
