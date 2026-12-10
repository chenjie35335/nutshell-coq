From Coq Require Import List ZArith PArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryRequestPipelineReturnBindings DUTMemoryRequestPipelineReturnTypes DUTMemoryRequestPipelineReturnBooleanModel ActualRegisterLane ParameterizedRFTransitionCone MemoryQueueStateCarry.
From NutProof Require DUTMemoryRequestPipelineReturnValueBase.
Module DUTMemoryRequestPipelineReturnFields2.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem field_5224 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5369%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5369_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5368%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5368_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5224%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5224_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5369 S5368.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5224%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5369%num)) (@Eref VarOrder.T (5368%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 30(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5224%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5369%num)) (@Eref VarOrder.T (5368%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5224 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5369 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5368 view) S5369 S5368 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5224_0.
 reflexivity.
Qed.
Theorem field_5367 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5367%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5367_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5367_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5367%positive ((@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (5389%num))))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5367 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5367%num((@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (5389%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 31(erefl true)))).
Qed.
Theorem field_4918 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5367%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5367_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 4918%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4918_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5367.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4918%num((@Eref VarOrder.T (5367%num)))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 32(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4918%num((@Eref VarOrder.T (5367%num)))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4918 view)in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5367 view) S5367 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4918_0.
 reflexivity.
Qed.
Theorem field_3599 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 3599%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3599_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3599_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.connection_one view 3599%positive ((@Eref VarOrder.T (71%num))) (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3599 view)(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 207 (erefl true))).
Qed.
Theorem field_5366 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5366%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5366_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5366_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5366%positive ((@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (5389%num))))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5366 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5366%num((@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (5389%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 33(erefl true)))).
Qed.
Theorem field_4916 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5366%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5366_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 4916%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4916_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5366.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4916%num((@Eref VarOrder.T (5366%num)))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 34(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4916%num((@Eref VarOrder.T (5366%num)))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4916 view)in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5366 view) S5366 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4916_0.
 reflexivity.
Qed.
Theorem field_5365 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 3599%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3599_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 4916%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4916_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5365%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5365_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S3599 S4916.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5365%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3599%num)) (@Eref VarOrder.T (4916%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 35(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5365%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3599%num)) (@Eref VarOrder.T (4916%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5365 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3599 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4916 view) S3599 S4916 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5365_0.
 reflexivity.
Qed.
Theorem field_5364 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 4918%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4918_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5365%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5365_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5364%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5364_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S4918 S5365.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5364%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (4918%num)) (@Eref VarOrder.T (5365%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 36(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5364%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (4918%num)) (@Eref VarOrder.T (5365%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5364 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4918 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5365 view) S4918 S5365 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5364_0.
 reflexivity.
Qed.
Theorem field_5272 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5224%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5224_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5364%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5364_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5272%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5272_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5224 S5364.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5272%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5224%num)) (@Eref VarOrder.T (5364%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 37(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5272%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5224%num)) (@Eref VarOrder.T (5364%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5272 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5224 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5364 view) S5224 S5364 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5272_0.
 reflexivity.
Qed.
Theorem field_5359 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5272%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5272_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5359%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5359_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5272.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5359%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5272%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 38(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5359%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5272%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5359 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5272 view) S5272 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5359_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5272_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5363 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5363%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5363_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5363_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5363%positive ((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (3619%num))))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5363 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5363%num((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (3619%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 39(erefl true)))).
Qed.
Theorem field_5361 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5363%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5363_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5361%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5361_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5363.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5361%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5363%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 40(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5361%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5363%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5361 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5363 view) S5363 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5361_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5363_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5362 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5362%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5362_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5362_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5362%positive ((@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (3619%num))))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5362 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5362%num((@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (3619%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 41(erefl true)))).
Qed.
Theorem field_5360 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5362%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5362_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5360%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5360_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5362.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5360%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5362%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 42(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5360%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5362%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5360 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5362 view) S5362 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5360_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5362_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5358 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5361%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5361_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5360%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5360_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5358%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5358_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5361 S5360.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5358%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5361%num)) (@Eref VarOrder.T (5360%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 43(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5358%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5361%num)) (@Eref VarOrder.T (5360%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5358 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5361 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5360 view) S5361 S5360 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5358_0.
 reflexivity.
Qed.
Theorem field_5357 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5359%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5359_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5358%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5358_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5357%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5357_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5359 S5358.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5357%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5359%num)) (@Eref VarOrder.T (5358%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 44(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5357%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5359%num)) (@Eref VarOrder.T (5358%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5357 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5359 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5358 view) S5359 S5358 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5357_0.
 reflexivity.
Qed.
Theorem field_5356 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5357%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5357_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5356%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5356_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5357 S4936.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5356%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5357%num)) (@Eref VarOrder.T (4936%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 45(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5356%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5357%num)) (@Eref VarOrder.T (4936%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5356 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5357 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4936 view) S5357 S4936 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5356_0.
 reflexivity.
Qed.
Theorem field_3598 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 3598%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3598_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3598_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.connection_one view 3598%positive ((@Eref VarOrder.T (65%num))) (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3598 view)(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 208 (erefl true))).
Qed.
Theorem field_5258 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 3598%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3598_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5258%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5258_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S3598.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5258%num((@Eref VarOrder.T (3598%num)))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 46(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5258%num((@Eref VarOrder.T (3598%num)))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5258 view)in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3598 view) S3598 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5258_0.
 reflexivity.
Qed.
Theorem field_5280 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5356%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5356_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5355%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5355_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5280%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5280_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5356 S5355.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5280%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5356%num)) (@Eref VarOrder.T (5355%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 48(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5280%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5356%num)) (@Eref VarOrder.T (5355%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5280 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5356 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5355 view) S5356 S5355 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5280_0.
 reflexivity.
Qed.
Theorem field_5042 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 Store.acc 5042%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5042_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S4298.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5042%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; false]) (@Eref VarOrder.T (4298%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 49(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5042%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; false]) (@Eref VarOrder.T (4298%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5042 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4298 view) S4298 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5042_0.
 destruct a,b,c;reflexivity.
Qed.
Theorem field_5059 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 Store.acc 5059%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5059_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S4298.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5059%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; false]) (@Eref VarOrder.T (4298%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 50(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5059%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; false]) (@Eref VarOrder.T (4298%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5059 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4298 view) S4298 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5059_0.
 destruct a,b,c;reflexivity.
Qed.
Theorem field_3644 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 3644%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3644_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3644_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.connection_one view 3644%positive ((@Econst VarOrder.T (Fuint 1) [:: true])) (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3644 view)(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 209 (erefl true))).
Qed.
Theorem field_3607 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 3607%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3607_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3607_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.connection_one view 3607%positive ((@Eref VarOrder.T (82%num))) (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3607 view)(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 210 (erefl true))).
Qed.
Theorem field_5093 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 3644%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3644_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 3607%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3607_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5093%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5093_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S3644 S3607.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5093%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3644%num)) (@Eref VarOrder.T (3607%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 51(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5093%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3644%num)) (@Eref VarOrder.T (3607%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5093 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3644 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3607 view) S3644 S3607 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5093_0.
 reflexivity.
Qed.
Theorem field_5005 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4286_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 3604%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3604_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5005%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5005_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S4286 S3604.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5005%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (4286%num)) (@Eref VarOrder.T (3604%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 52(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5005%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (4286%num)) (@Eref VarOrder.T (3604%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5005 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4286 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3604 view) S4286 S3604 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5005_0.
 reflexivity.
Qed.
Theorem field_5339 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5339%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5339_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5339_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5339%positive ((@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (5195%num))))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5339 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5339%num((@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (5195%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 53(erefl true)))).
Qed.
Theorem field_5152 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5339%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5339_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5152%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5152_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5339.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5152%num((@Eref VarOrder.T (5339%num)))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 54(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5152%num((@Eref VarOrder.T (5339%num)))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5152 view)in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5339 view) S5339 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5152_0.
 reflexivity.
Qed.
Theorem field_5338 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5338%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5338_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5338_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5338%positive ((@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (5195%num))))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5338 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5338%num((@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (5195%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 55(erefl true)))).
Qed.
Theorem field_5150 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5338%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5338_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5150%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5150_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5338.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5150%num((@Eref VarOrder.T (5338%num)))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 56(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5150%num((@Eref VarOrder.T (5338%num)))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5150 view)in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5338 view) S5338 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5150_0.
 reflexivity.
Qed.
Print Assumptions field_5150.
End DUTMemoryRequestPipelineReturnFields2.
