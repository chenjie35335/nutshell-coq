From Coq Require Import List ZArith PArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryRequestPipelineReturnBindings DUTMemoryRequestPipelineReturnTypes DUTMemoryRequestPipelineReturnBooleanModel ActualRegisterLane ParameterizedRFTransitionCone MemoryQueueStateCarry.
From NutProof Require DUTMemoryRequestPipelineReturnValueBase.
Module DUTMemoryRequestPipelineReturnFields7.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem field_5162 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5162%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5162_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5162_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5162%positive ((@Eprim_unop VarOrder.T (Uextr 7 7) (@Eref VarOrder.T (5195%num))))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5162 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5162%num((@Eprim_unop VarOrder.T (Uextr 7 7) (@Eref VarOrder.T (5195%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 176(erefl true)))).
Qed.
Theorem field_5143 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5162%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5162_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5143%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5143_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5162.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5143%num((@Eref VarOrder.T (5162%num)))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 177(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5143%num((@Eref VarOrder.T (5162%num)))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5143 view)in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5162 view) S5162 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5143_0.
 reflexivity.
Qed.
Theorem field_5161 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5143%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5143_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5161%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5161_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5143.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5161%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5143%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 178(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5161%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5143%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5161 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5143 view) S5143 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5161_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5143_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5160 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5160%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5160_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5160_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5160%positive ((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (3619%num))))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5160 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5160%num((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (3619%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 179(erefl true)))).
Qed.
Theorem field_5158 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5161%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5161_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5160%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5160_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5158%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5158_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5161 S5160.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5158%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5161%num)) (@Eref VarOrder.T (5160%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 180(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5158%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5161%num)) (@Eref VarOrder.T (5160%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5158 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5161 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5160 view) S5161 S5160 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5158_0.
 reflexivity.
Qed.
Theorem field_5134 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5159%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5159_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5158%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5158_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5134%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5134_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5159 S5158.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5134%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5159%num)) (@Eref VarOrder.T (5158%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 181(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5134%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5159%num)) (@Eref VarOrder.T (5158%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5134 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5159 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5158 view) S5159 S5158 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5134_0.
 reflexivity.
Qed.
Theorem field_5133 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5134%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5134_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5133%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5133_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5133_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5133_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5134.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5133%num((@Emux VarOrder.T (@Eref VarOrder.T (5134%num)) (@Econst VarOrder.T (Fuint 3) [:: true; true; false]) (@Econst VarOrder.T (Fuint 3) [:: false; false; true])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 182(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5133%num((@Emux VarOrder.T (@Eref VarOrder.T (5134%num)) (@Econst VarOrder.T (Fuint 3) [:: true; true; false]) (@Econst VarOrder.T (Fuint 3) [:: false; false; true])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5133 view)in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5134 view) S5134 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5133_0 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5133_1 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5133_2.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5134_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5126 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5132%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5132_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5133%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5133_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5133_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5133_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5126%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5126_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5126_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5126_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5132 S5133.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5126%num((@Emux VarOrder.T (@Eref VarOrder.T (5132%num)) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Eref VarOrder.T (5133%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 183(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5126%num((@Emux VarOrder.T (@Eref VarOrder.T (5132%num)) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Eref VarOrder.T (5133%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5126 view)in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5132 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5133 view) S5132 S5133 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5126_0 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5126_1 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5126_2.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5132_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5114 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5116%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5116_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5126%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5126_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5126_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5126_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 Store.acc 5114%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5114_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5114_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5114_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5116 S5126 S4298.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5114%num((@Emux VarOrder.T (@Eref VarOrder.T (5116%num)) (@Eref VarOrder.T (5126%num)) (@Eref VarOrder.T (4298%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 184(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5114%num((@Emux VarOrder.T (@Eref VarOrder.T (5116%num)) (@Eref VarOrder.T (5126%num)) (@Eref VarOrder.T (4298%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5114 view)in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5116 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5126 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4298 view) S5116 S5126 S4298 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5114_0 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5114_1 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5114_2.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5116_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5107 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5109%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5109_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5115%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5115_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5115_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5115_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5114%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5114_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5114_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5114_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5107%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5107_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5107_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5107_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5109 S5115 S5114.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5107%num((@Emux VarOrder.T (@Eref VarOrder.T (5109%num)) (@Eref VarOrder.T (5115%num)) (@Eref VarOrder.T (5114%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 185(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5107%num((@Emux VarOrder.T (@Eref VarOrder.T (5109%num)) (@Eref VarOrder.T (5115%num)) (@Eref VarOrder.T (5114%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5107 view)in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5109 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5115 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5114 view) S5109 S5115 S5114 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5107_0 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5107_1 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5107_2.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5109_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5099 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5005%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5005_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5107%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5107_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5107_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5107_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5099%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5099_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5099_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5099_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5005 S5107.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5099%num((@Emux VarOrder.T (@Eref VarOrder.T (5005%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (5107%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 186(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5099%num((@Emux VarOrder.T (@Eref VarOrder.T (5005%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (5107%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5099 view)in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5005 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5107 view) S5005 S5107 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5099_0 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5099_1 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5099_2.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5005_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5070 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5093%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5093_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5099%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5099_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5099_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5099_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 Store.acc 5070%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5070_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5070_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5070_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5093 S5099 S4298.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5070%num((@Emux VarOrder.T (@Eref VarOrder.T (5093%num)) (@Eref VarOrder.T (5099%num)) (@Eref VarOrder.T (4298%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 187(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5070%num((@Emux VarOrder.T (@Eref VarOrder.T (5093%num)) (@Eref VarOrder.T (5099%num)) (@Eref VarOrder.T (4298%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5070 view)in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5093 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5099 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4298 view) S5093 S5099 S4298 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5070_0 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5070_1 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5070_2.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5093_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5076 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 Store.acc 5076%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5076_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S4298.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5076%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; true; false]) (@Eref VarOrder.T (4298%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 188(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5076%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; true; false]) (@Eref VarOrder.T (4298%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5076 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4298 view) S4298 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5076_0.
 destruct a,b,c;reflexivity.
Qed.
Theorem field_5091 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 3608%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3608_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 3650%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3650_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5091%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5091_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S3608 S3650.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5091%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3608%num)) (@Eref VarOrder.T (3650%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 189(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5091%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3608%num)) (@Eref VarOrder.T (3650%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5091 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3608 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3650 view) S3608 S3650 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5091_0.
 reflexivity.
Qed.
Theorem field_5090 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5091%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5091_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 Store.acc 5090%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5090_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5090_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5090_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5091 S4298.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5090%num((@Emux VarOrder.T (@Eref VarOrder.T (5091%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (4298%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 190(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5090%num((@Emux VarOrder.T (@Eref VarOrder.T (5091%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (4298%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5090 view)in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5091 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4298 view) S5091 S4298 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5090_0 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5090_1 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5090_2.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5091_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5080 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5005%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5005_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5090%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5090_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5090_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5090_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5080%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5080_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5080_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5080_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5005 S5090.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5080%num((@Emux VarOrder.T (@Eref VarOrder.T (5005%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (5090%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 191(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5080%num((@Emux VarOrder.T (@Eref VarOrder.T (5005%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (5090%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5080 view)in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5005 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5090 view) S5005 S5090 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5080_0 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5080_1 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5080_2.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5005_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5082 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 Store.acc 5082%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5082_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S4298.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5082%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (4298%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 192(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5082%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (4298%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5082 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4298 view) S4298 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5082_0.
 destruct a,b,c;reflexivity.
Qed.
Theorem field_3616 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 3616%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3616_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3616_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.connection_one view 3616%positive ((@Eref VarOrder.T (3615%num))) (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3616 view)(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 215 (erefl true))).
Qed.
Theorem field_3700 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3700_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3700_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.connection_one view 3700%positive ((@Eref VarOrder.T (4325%num))) (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3700 view)(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 216 (erefl true))).
Qed.
Theorem field_5089 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 3616%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3616_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3700_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5089%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5089_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S3616 S3700.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5089%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3616%num)) (@Eref VarOrder.T (3700%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 193(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5089%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3616%num)) (@Eref VarOrder.T (3700%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5089 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3616 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3700 view) S3616 S3700 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5089_0.
 reflexivity.
Qed.
Theorem field_5088 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5089%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5089_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 3604%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3604_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5088%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5088_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5089 S3604.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5088%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5089%num)) (@Eref VarOrder.T (3604%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 194(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5088%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5089%num)) (@Eref VarOrder.T (3604%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5088 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5089 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3604 view) S5089 S3604 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5088_0.
 reflexivity.
Qed.
Theorem field_4288 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 size(Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->
 Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4288_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> Width. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4288_0. change(Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~is_zero(Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view))]). exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.normalize_one _ Width).
Qed.
Theorem field_5087 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5088%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5088_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4288_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5087%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5087_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5088 S4288.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5087%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5088%num)) (@Eref VarOrder.T (4288%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 195(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5087%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5088%num)) (@Eref VarOrder.T (4288%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5087 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5088 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4288 view) S5088 S4288 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5087_0.
 reflexivity.
Qed.
Theorem field_5085 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5087%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5087_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 Store.acc 5085%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5085_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5085_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5085_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5087 S4298.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5085%num((@Emux VarOrder.T (@Eref VarOrder.T (5087%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (4298%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 196(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5085%num((@Emux VarOrder.T (@Eref VarOrder.T (5087%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (4298%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5085 view)in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5087 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4298 view) S5087 S4298 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5085_0 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5085_1 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5085_2.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5087_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5086 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 Store.acc 5086%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5086_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S4298.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5086%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Eref VarOrder.T (4298%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 197(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5086%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Eref VarOrder.T (4298%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5086 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4298 view) S4298 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5086_0.
 destruct a,b,c;reflexivity.
Qed.
Theorem field_5084 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5086%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5086_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 Store.acc 5084%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5084_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5084_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5084_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5086 S4298.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5084%num((@Emux VarOrder.T (@Eref VarOrder.T (5086%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (4298%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 198(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5084%num((@Emux VarOrder.T (@Eref VarOrder.T (5086%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (4298%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5084 view)in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5086 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4298 view) S5086 S4298 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5084_0 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5084_1 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5084_2.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5086_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5079 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5082%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5082_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5085%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5085_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5085_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5085_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5084%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5084_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5084_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5084_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5079%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5079_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5079_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5079_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5082 S5085 S5084.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5079%num((@Emux VarOrder.T (@Eref VarOrder.T (5082%num)) (@Eref VarOrder.T (5085%num)) (@Eref VarOrder.T (5084%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 199(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5079%num((@Emux VarOrder.T (@Eref VarOrder.T (5082%num)) (@Eref VarOrder.T (5085%num)) (@Eref VarOrder.T (5084%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5079 view)in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5082 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5085 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5084 view) S5082 S5085 S5084 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5079_0 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5079_1 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5079_2.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5082_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5069 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5076%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5076_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5080%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5080_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5080_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5080_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5079%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5079_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5079_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5079_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5069%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5069_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5069_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5069_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5076 S5080 S5079.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5069%num((@Emux VarOrder.T (@Eref VarOrder.T (5076%num)) (@Eref VarOrder.T (5080%num)) (@Eref VarOrder.T (5079%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 200(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5069%num((@Emux VarOrder.T (@Eref VarOrder.T (5076%num)) (@Eref VarOrder.T (5080%num)) (@Eref VarOrder.T (5079%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5069 view)in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5076 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5080 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5079 view) S5076 S5080 S5079 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5069_0 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5069_1 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5069_2.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5076_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5056 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5059%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5059_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5070%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5070_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5070_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5070_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5069%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5069_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5069_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5069_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5056%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5056_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5056_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5056_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5059 S5070 S5069.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5056%num((@Emux VarOrder.T (@Eref VarOrder.T (5059%num)) (@Eref VarOrder.T (5070%num)) (@Eref VarOrder.T (5069%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 201(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5056%num((@Emux VarOrder.T (@Eref VarOrder.T (5059%num)) (@Eref VarOrder.T (5070%num)) (@Eref VarOrder.T (5069%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5056 view)in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5059 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5070 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5069 view) S5059 S5070 S5069 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5056_0 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5056_1 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5056_2.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5059_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5038 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5042%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5042_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5057%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5057_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5057_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5057_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5056%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5056_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5056_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5056_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5038%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5038_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5038_1([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5038_2([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5042 S5057 S5056.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5038%num((@Emux VarOrder.T (@Eref VarOrder.T (5042%num)) (@Eref VarOrder.T (5057%num)) (@Eref VarOrder.T (5056%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 202(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5038%num((@Emux VarOrder.T (@Eref VarOrder.T (5042%num)) (@Eref VarOrder.T (5057%num)) (@Eref VarOrder.T (5056%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5038 view)in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5042 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5057 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5056 view) S5042 S5057 S5056 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5038_0 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5038_1 , DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5038_2.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5042_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Print Assumptions field_5038.
End DUTMemoryRequestPipelineReturnFields7.
