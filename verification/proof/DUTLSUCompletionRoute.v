From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts DUTLSUCompletionRouteBindings ParameterizedRFTransitionCone BooleanNodeZero ActualRegisterLane.
Module DUTLSUCompletionRoute.
Module B:=DUTLSUCompletionRouteBindings.DUTLSUCompletionRouteBindings.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member := apply B.member_pending; cbn[B.statements List.In];tauto.
Ltac typ := apply B.wire_type; cbn[B.wires List.In];tauto.
Theorem lsu_incomplete_disables_consume {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc 7967%num(L.lane_store view)=from_nat 3 1 ->
 Store.acc 41741%num(L.lane_store view)=[::false] ->
 Store.acc 8256%num(L.lane_store view)=[::false].
Proof.
 intros FU Incomplete.
 have T7967:TE.vtyp 7967%num(V.view_types view)=Fuint 3 by typ.
 have T8009:TE.vtyp 8009%num(V.view_types view)=Fuint 1 by typ.
 have T41741:TE.vtyp 41741%num(V.view_types view)=Fuint 1 by typ.
 have T41740:TE.vtyp 41740%num(V.view_types view)=Fuint 1 by typ.
 have T8318:TE.vtyp 8318%num(V.view_types view)=Fuint 1 by typ.
 have T7952:TE.vtyp 7952%num(V.view_types view)=Fuint 1 by typ.
 have N41752:=V.view_nodes view 41752%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (7967%num)))) ltac:(member).
 have [T41752 E41752]:=P.node_legacy choices phase [::](V.view_types view)(L.lane_store view) _ _ N41752 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41752, E41752.
 rewrite ?T7967 ?T8009 ?T41741 ?T41740 ?T8318 ?T7952 in T41752, E41752.
 rewrite value_binary !P.value_ref !P.value_literal in E41752.
 cbn [LoFirrtl.type_of_fexpr] in E41752. rewrite T7967 FU in E41752.
 have Z41752:Store.acc 41752%num(L.lane_store view)=[::false] by exact E41752.
 have N41753:=V.view_nodes view 41753%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (7967%num)))) ltac:(member).
 have [T41753 E41753]:=P.node_legacy choices phase [::](V.view_types view)(L.lane_store view) _ _ N41753 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41753, E41753.
 rewrite ?T7967 ?T8009 ?T41741 ?T41740 ?T8318 ?T7952 ?T41752 in T41753, E41753.
 rewrite value_binary !P.value_ref !P.value_literal in E41753.
 cbn [LoFirrtl.type_of_fexpr] in E41753. rewrite T7967 FU in E41753.
 have Z41753:Store.acc 41753%num(L.lane_store view)=[::true] by exact E41753.
 have N41751:=V.view_nodes view 41751%num ((@Emux VarOrder.T (@Eref VarOrder.T (41753%num)) (@Eref VarOrder.T (41741%num)) (@Econst VarOrder.T (Fuint 1) [:: true]))) ltac:(member).
 have [T41751 E41751]:=P.node_legacy choices phase [::](V.view_types view)(L.lane_store view) _ _ N41751 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41751, E41751.
 rewrite ?T7967 ?T8009 ?T41741 ?T41740 ?T8318 ?T7952 ?T41752 ?T41753 in T41751, E41751.
 rewrite P.value_mux in E41751. cbn [LoFirrtl.type_of_fexpr] in E41751.
 rewrite T41741 !P.value_ref ?P.value_literal Z41753 Incomplete in E41751.
 have Z41751:Store.acc 41751%num(L.lane_store view)=[::false] by exact E41751.
 have N41750:=V.view_nodes view 41750%num ((@Emux VarOrder.T (@Eref VarOrder.T (41752%num)) (@Eref VarOrder.T (41740%num)) (@Eref VarOrder.T (41751%num)))) ltac:(member).
 have [T41750 E41750]:=P.node_legacy choices phase [::](V.view_types view)(L.lane_store view) _ _ N41750 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41750, E41750.
 rewrite ?T7967 ?T8009 ?T41741 ?T41740 ?T8318 ?T7952 ?T41752 ?T41753 ?T41751 in T41750, E41750.
 rewrite P.value_mux in E41750. cbn [LoFirrtl.type_of_fexpr] in E41750.
 rewrite T41740 T41751 !P.value_ref ?P.value_literal Z41752 Z41751 in E41750.
 have Z41750:Store.acc 41750%num(L.lane_store view)=[::false] by exact E41750.
 have N41702:=V.view_nodes view 41702%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 8009%num)(@Eref VarOrder.T 41750%num)) ltac:(member).
 have Z41702:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](V.view_types view)(L.lane_store view) 41702%num 8009%num 41750%num T8009 T41750 (or_intror Z41750) N41702.
 have Alias:=L.lane_reference_connection view 8318%num 41702%num 1 ltac:(member) T8318.
 have Z8318:Store.acc 8318%num(L.lane_store view)=[::false] by rewrite Alias Z41702.
 exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](V.view_types view)(L.lane_store view) 8256%num 8318%num 7952%num T8318 T7952 (or_introl Z8318) (V.view_nodes view 8256%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 8318%num)(@Eref VarOrder.T 7952%num)) ltac:(member))).
Qed.
Print Assumptions lsu_incomplete_disables_consume.
End DUTLSUCompletionRoute.
