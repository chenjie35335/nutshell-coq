From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryQuerySelectorBindings DUTMemoryQueryADCongruence ActualRegisterLane ParameterizedRFTransitionCone MemoryQueueControlStep.
Module DUTMemoryQuerySelector.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma random_mask_type {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 TE.vtyp 5424%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4.
Proof.
 have T4306:=DUTMemoryQuerySelectorBindings.DUTMemoryQuerySelectorBindings.wire_type choices phase previous inputs states view 4306%num 64 ltac:(cbn[DUTMemoryQuerySelectorBindings.DUTMemoryQuerySelectorBindings.wires List.In];tauto).
 have N5426:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5426%num (@Eprim_unop VarOrder.T (Uextr 1 0) (@Eref VarOrder.T (4306%num)))(DUTMemoryQuerySelectorBindings.DUTMemoryQuerySelectorBindings.statement_by_index 0(erefl true)).
 have[T5426 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5426%num (@Eprim_unop VarOrder.T (Uextr 1 0) (@Eref VarOrder.T (4306%num))) N5426(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in T5426. rewrite ?T4306 in T5426.
 have N5424:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5424%num (@Eprim_binop VarOrder.T Bdshl (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (5426%num)))(DUTMemoryQuerySelectorBindings.DUTMemoryQuerySelectorBindings.statement_by_index 1(erefl true)).
 have[T5424 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)5424%num (@Eprim_binop VarOrder.T Bdshl (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (5426%num))) N5424(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in T5424. rewrite ?T5426 in T5424.
 exact T5424.
Qed.
Theorem hit_same_selector {choices phase0 previous0 inputs0 states0 phase1 previous1 inputs1 states1}
 (left:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase0 previous0 inputs0 states0)
 (right:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase1 previous1 inputs1 states1):
 DUTMemoryQueryADCongruence.DUTMemoryQueryADCongruence.same_field left right 5425%num ->
 Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store left)=[::true] ->
 Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store right)=[::true] ->
 DUTMemoryQueryADCongruence.DUTMemoryQueryADCongruence.same_field left right 4260%num.
Proof.
 move=>[T5425 V5425] Hit0 Hit1.
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes left 4260%num (@Emux VarOrder.T (@Eref VarOrder.T (4936%num)) (@Eref VarOrder.T (5425%num)) (@Eref VarOrder.T (5424%num)))(DUTMemoryQuerySelectorBindings.DUTMemoryQuerySelectorBindings.statement_by_index 2(erefl true)).
 have[T0 V0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types left)(ActualRegisterLane.ActualRegisterLane.lane_store left)4260%num (@Emux VarOrder.T (@Eref VarOrder.T (4936%num)) (@Eref VarOrder.T (5425%num)) (@Eref VarOrder.T (5424%num))) N0(erefl true).
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes right 4260%num (@Emux VarOrder.T (@Eref VarOrder.T (4936%num)) (@Eref VarOrder.T (5425%num)) (@Eref VarOrder.T (5424%num)))(DUTMemoryQuerySelectorBindings.DUTMemoryQuerySelectorBindings.statement_by_index 2(erefl true)).
 have[T1 V1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types right)(ActualRegisterLane.ActualRegisterLane.lane_store right)4260%num (@Emux VarOrder.T (@Eref VarOrder.T (4936%num)) (@Eref VarOrder.T (5425%num)) (@Eref VarOrder.T (5424%num))) N1(erefl true).
 split.
 - rewrite T0 T1. cbn[LoFirrtl.type_of_fexpr]. by rewrite T5425 (random_mask_type left)(random_mask_type right).
 - rewrite V0 V1 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux.
   cbn[LoFirrtl.type_of_fexpr]. rewrite (random_mask_type left)(random_mask_type right) T5425.
   rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Hit0 Hit1 V5425.
   reflexivity.
Qed.
Print Assumptions random_mask_type.
Print Assumptions hit_same_selector.
End DUTMemoryQuerySelector.
