From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts DUTLSUCompletionRouteBindings ParameterizedRFTransitionCone BooleanNodeZero ActualRegisterLane.
Module DUTLSUCompletionRoute.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply NutProof.DUTLSUCompletionRouteBindings.DUTLSUCompletionRouteBindings.member_pending; cbn[NutProof.DUTLSUCompletionRouteBindings.DUTLSUCompletionRouteBindings.statements List.In];tauto.
Ltac typ := apply NutProof.DUTLSUCompletionRouteBindings.DUTLSUCompletionRouteBindings.wire_type; cbn[NutProof.DUTLSUCompletionRouteBindings.DUTLSUCompletionRouteBindings.wires List.In];tauto.
Theorem lsu_incomplete_disables_consume {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 Store.acc 41741%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros FU Incomplete.
 have T7967:TE.vtyp 7967%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by typ.
 have T8009:TE.vtyp 8009%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T41741:TE.vtyp 41741%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T41740:TE.vtyp 41740%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T8318:TE.vtyp 8318%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T7952:TE.vtyp 7952%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have N41752:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41752%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (7967%num)))) ltac:(member).
 have [T41752 E41752]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ N41752 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41752, E41752.
 rewrite ?T7967 ?T8009 ?T41741 ?T41740 ?T8318 ?T7952 in T41752, E41752.
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E41752.
 cbn [LoFirrtl.type_of_fexpr] in E41752. rewrite T7967 FU in E41752.
 have Z41752:Store.acc 41752%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by exact E41752.
 have N41753:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41753%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (7967%num)))) ltac:(member).
 have [T41753 E41753]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ N41753 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41753, E41753.
 rewrite ?T7967 ?T8009 ?T41741 ?T41740 ?T8318 ?T7952 ?T41752 in T41753, E41753.
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E41753.
 cbn [LoFirrtl.type_of_fexpr] in E41753. rewrite T7967 FU in E41753.
 have Z41753:Store.acc 41753%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] by exact E41753.
 have N41751:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41751%num ((@Emux VarOrder.T (@Eref VarOrder.T (41753%num)) (@Eref VarOrder.T (41741%num)) (@Econst VarOrder.T (Fuint 1) [:: true]))) ltac:(member).
 have [T41751 E41751]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ N41751 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41751, E41751.
 rewrite ?T7967 ?T8009 ?T41741 ?T41740 ?T8318 ?T7952 ?T41752 ?T41753 in T41751, E41751.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E41751. cbn [LoFirrtl.type_of_fexpr] in E41751.
 rewrite T41741 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Z41753 Incomplete in E41751.
 have Z41751:Store.acc 41751%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by exact E41751.
 have N41750:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41750%num ((@Emux VarOrder.T (@Eref VarOrder.T (41752%num)) (@Eref VarOrder.T (41740%num)) (@Eref VarOrder.T (41751%num)))) ltac:(member).
 have [T41750 E41750]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ N41750 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41750, E41750.
 rewrite ?T7967 ?T8009 ?T41741 ?T41740 ?T8318 ?T7952 ?T41752 ?T41753 ?T41751 in T41750, E41750.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E41750. cbn [LoFirrtl.type_of_fexpr] in E41750.
 rewrite T41740 T41751 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Z41752 Z41751 in E41750.
 have Z41750:Store.acc 41750%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by exact E41750.
 have N41702:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41702%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 8009%num)(@Eref VarOrder.T 41750%num)) ltac:(member).
 have Z41702:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 41702%num 8009%num 41750%num T8009 T41750 (or_intror Z41750) N41702.
 have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8318%num 41702%num 1 ltac:(member) T8318.
 have Z8318:Store.acc 8318%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite Alias Z41702.
 exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 8256%num 8318%num 7952%num T8318 T7952 (or_introl Z8318) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8256%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 8318%num)(@Eref VarOrder.T 7952%num)) ltac:(member))).
Qed.
Print Assumptions lsu_incomplete_disables_consume.
End DUTLSUCompletionRoute.
