From Coq Require Import List ZArith PArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryRequestPipelineReturnBindings DUTMemoryRequestPipelineReturnTypes DUTMemoryRequestPipelineReturnBooleanModel ActualRegisterLane ParameterizedRFTransitionCone MemoryQueueStateCarry.
From NutProof Require DUTMemoryRequestPipelineReturnValueBase.
Module DUTMemoryRequestPipelineReturnFields4.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem field_5315 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5315%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5315_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5315_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5315%positive ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (3601%num)) (@Econst VarOrder.T (Fuint 1) [:: true])))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5315 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5315%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (3601%num)) (@Econst VarOrder.T (Fuint 1) [:: true])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 87(erefl true)))).
Qed.
Theorem field_5313 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5315%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5315_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5144%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5144_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5313%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5313_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5315 S5144.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5313%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5315%num)) (@Eref VarOrder.T (5144%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 88(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5313%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5315%num)) (@Eref VarOrder.T (5144%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5313 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5315 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5144 view) S5315 S5144 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5313_0.
 reflexivity.
Qed.
Theorem field_5314 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 3600%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3600_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5314%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5314_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S3600.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5314%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (3600%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 89(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5314%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (3600%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5314 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3600 view) S3600 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5314_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3600_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5312 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5314%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5314_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5312%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5312_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5314.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5312%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5314%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 90(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5312%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5314%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5312 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5314 view) S5314 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5312_0.
 reflexivity.
Qed.
Theorem field_5311 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5313%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5313_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5312%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5312_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5311%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5311_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5313 S5312.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5311%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5313%num)) (@Eref VarOrder.T (5312%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 91(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5311%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5313%num)) (@Eref VarOrder.T (5312%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5311 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5313 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5312 view) S5313 S5312 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5311_0.
 reflexivity.
Qed.
Theorem field_5309 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5311%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5311_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5309%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5309_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5311.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5309%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5311%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 92(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5309%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5311%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5309 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5311 view) S5311 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5309_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5311_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5164 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5310%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5310_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5309%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5309_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5164%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5164_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5310 S5309.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5164%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5310%num)) (@Eref VarOrder.T (5309%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 93(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5164%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5310%num)) (@Eref VarOrder.T (5309%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5164 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5310 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5309 view) S5310 S5309 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5164_0.
 reflexivity.
Qed.
Theorem field_5308 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 3599%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3599_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5150%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5150_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5308%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5308_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S3599 S5150.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5308%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3599%num)) (@Eref VarOrder.T (5150%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 94(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5308%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3599%num)) (@Eref VarOrder.T (5150%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5308 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3599 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5150 view) S3599 S5150 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5308_0.
 reflexivity.
Qed.
Theorem field_5307 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5152%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5152_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5308%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5308_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5307%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5307_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5152 S5308.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5307%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5152%num)) (@Eref VarOrder.T (5308%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 95(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5307%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5152%num)) (@Eref VarOrder.T (5308%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5307 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5152 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5308 view) S5152 S5308 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5307_0.
 reflexivity.
Qed.
Theorem field_5306 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5164%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5164_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5307%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5307_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5306%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5306_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5164 S5307.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5306%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5164%num)) (@Eref VarOrder.T (5307%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 96(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5306%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5164%num)) (@Eref VarOrder.T (5307%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5306 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5164 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5307 view) S5164 S5307 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5306_0.
 reflexivity.
Qed.
Theorem field_5301 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5306%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5306_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5301_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5306.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5301%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5306%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 97(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5301%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5306%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5301 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5306 view) S5306 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5301_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5306_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5305 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5305%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5305_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5305_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5305%positive ((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (3619%num))))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5305 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5305%num((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (3619%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 98(erefl true)))).
Qed.
Theorem field_5303 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5305%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5305_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5303%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5303_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5305.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5303%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5305%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 99(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5303%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5305%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5303 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5305 view) S5305 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5303_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5305_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5304 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5304%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5304_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5304_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5304%positive ((@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (3619%num))))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5304 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5304%num((@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (3619%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 100(erefl true)))).
Qed.
Theorem field_5302 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5304%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5304_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5302%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5302_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5304.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5302%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5304%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 101(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5302%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5304%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5302 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5304 view) S5304 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5302_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5304_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5300 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5303%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5303_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5302%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5302_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5300%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5300_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5303 S5302.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5300%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5303%num)) (@Eref VarOrder.T (5302%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 102(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5300%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5303%num)) (@Eref VarOrder.T (5302%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5300 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5303 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5302 view) S5303 S5302 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5300_0.
 reflexivity.
Qed.
Theorem field_5296 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5301_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5300%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5300_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5296%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5296_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5301 S5300.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5296%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5301%num)) (@Eref VarOrder.T (5300%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 103(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5296%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5301%num)) (@Eref VarOrder.T (5300%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5296 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5301 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5300 view) S5301 S5300 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5296_0.
 reflexivity.
Qed.
Theorem field_5299 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5164%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5164_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5149%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5149_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5299_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5164 S5149.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5299%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5164%num)) (@Eref VarOrder.T (5149%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 104(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5299%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5164%num)) (@Eref VarOrder.T (5149%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5299 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5164 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5149 view) S5164 S5149 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5299_0.
 reflexivity.
Qed.
Theorem field_5298 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5299_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5298_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5299.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5298%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5299%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 105(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5298%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5299%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5298 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5299 view) S5299 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5298_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5299_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5297 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5297_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5297_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5297%positive ((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (3619%num))))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5297 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5297%num((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (3619%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 106(erefl true)))).
Qed.
Theorem field_5295 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5298_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5297_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5295%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5295_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5298 S5297.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5295%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5298%num)) (@Eref VarOrder.T (5297%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 107(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5295%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5298%num)) (@Eref VarOrder.T (5297%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5295 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5298 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5297 view) S5298 S5297 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5295_0.
 reflexivity.
Qed.
Theorem field_5132 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5296%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5296_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5295%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5295_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5132%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5132_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5296 S5295.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5132%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5296%num)) (@Eref VarOrder.T (5295%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 108(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5132%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5296%num)) (@Eref VarOrder.T (5295%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5132 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5296 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5295 view) S5296 S5295 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5132_0.
 reflexivity.
Qed.
Theorem field_5294 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5294_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5294_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5294%positive ((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (3619%num))))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5294 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5294%num((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (3619%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 109(erefl true)))).
Qed.
Theorem field_5292 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5294_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5292%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5292_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5294.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5292%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5294%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 110(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5292%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5294%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5292 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5294 view) S5294 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5292_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5294_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5293 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5293%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5293_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5293_0.
 exact(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5293%positive ((@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (3619%num))))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5293 view)(erefl true)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5293%num((@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (3619%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 111(erefl true)))).
Qed.
Theorem field_5291 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5293%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5293_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5291%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5291_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5293.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5291%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5293%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 112(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5291%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5293%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5291 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5293 view) S5293 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5291_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5293_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5290 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5292%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5292_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5291%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5291_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5290%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5290_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5292 S5291.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5290%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5292%num)) (@Eref VarOrder.T (5291%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 113(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5290%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5292%num)) (@Eref VarOrder.T (5291%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5290 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5292 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5291 view) S5292 S5291 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5290_0.
 reflexivity.
Qed.
Theorem field_5289 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5258%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5258_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5289%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5289_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5258.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5289%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5258%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 114(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5289%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5258%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5289 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5258 view) S5258 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5289_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5258_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Theorem field_5288 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5290%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5290_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5289%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5289_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5288%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5288_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5290 S5289.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5288%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5290%num)) (@Eref VarOrder.T (5289%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 115(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5288%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5290%num)) (@Eref VarOrder.T (5289%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5288 view)in Value.
 rewrite value_binary in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5290 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5289 view) S5290 S5289 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5288_0.
 reflexivity.
Qed.
Theorem field_5287 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5132%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5132_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5288%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5288_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5280%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5280_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] ->
 Store.acc 5287%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5287_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> S5132 S5288 S5280.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5287%num((@Emux VarOrder.T (@Eref VarOrder.T (5132%num)) (@Eref VarOrder.T (5288%num)) (@Eref VarOrder.T (5280%num))))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 116(erefl true)).
 have[Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5287%num((@Emux VarOrder.T (@Eref VarOrder.T (5132%num)) (@Eref VarOrder.T (5288%num)) (@Eref VarOrder.T (5280%num))))Node(erefl true).
 rewrite -Typed (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5287 view)in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5132 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5288 view) ?(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5280 view) S5132 S5288 S5280 in Value.
 rewrite Value. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5287_0.
 by case: (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5132_0([::a;b;c])(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
Qed.
Print Assumptions field_5287.
End DUTMemoryRequestPipelineReturnFields4.
