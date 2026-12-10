From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require DUTIssueCaptureProgress DUTLSUOuterCompletionBindings DUTLSUOuterCompletionTypes DUTLSExecMisaligned EXValidFields EXValidBindings EXWBCheckerTokenStep EffectiveWriteIntent.
From NutProof Require Import NutCoreModel LoExpressionFacts DUTLSUCompletionRouteBindings ParameterizedRFTransitionCone BooleanNodeZero ActualRegisterLane.
Module DUTLSUCompleteConsume.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply DUTLSUCompletionRouteBindings.DUTLSUCompletionRouteBindings.member_pending; cbn[DUTLSUCompletionRouteBindings.DUTLSUCompletionRouteBindings.statements List.In];tauto.
Ltac typ := apply DUTLSUCompletionRouteBindings.DUTLSUCompletionRouteBindings.wire_type; cbn[DUTLSUCompletionRouteBindings.DUTLSUCompletionRouteBindings.wires List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem idle_inner_complete :Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->Store.acc 45257%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 41741%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Idle Complete.
 have T44938:TE.vtyp 44938%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3.
 { apply DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.wire_type. cbn[DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.wires List.In];tauto. }
 have T45035:TE.vtyp 45035%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.wire_type. cbn[DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.wires List.In];tauto. }
 have T41741:TE.vtyp 41741%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.wire_type. cbn[DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.wires List.In];tauto. }
 have T44995:TE.vtyp 44995%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.node_type. cbn[DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.targets List.In];tauto. }
 have T45020:TE.vtyp 45020%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.node_type. cbn[DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.targets List.In];tauto. }
 have T45019:TE.vtyp 45019%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.node_type. cbn[DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.targets List.In];tauto. }
 have T45011:TE.vtyp 45011%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.node_type. cbn[DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.targets List.In];tauto. }
 have N44911:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44911%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (44938%num))))ltac:(apply DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.member_pending;cbn[DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.statements List.In];tauto).
 have N45020:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45020%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45035%num)) (@Eref VarOrder.T (44995%num))))ltac:(apply DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.member_pending;cbn[DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.statements List.In];tauto).
 have N45011:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45011%num((@Emux VarOrder.T (@Eref VarOrder.T (44911%num)) (@Eref VarOrder.T (45020%num)) (@Eref VarOrder.T (45019%num))))ltac:(apply DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.member_pending;cbn[DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.statements List.In];tauto).
 have N44983:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44983%num((@Emux VarOrder.T (@Eref VarOrder.T (45010%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (45011%num))))ltac:(apply DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.member_pending;cbn[DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.statements List.In];tauto).
 have [_ Guard]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N44911 erefl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard. rewrite T44938 Idle in Guard.
 have G:Store.acc 44911%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by exact Guard.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 45035%num 45257%num 1
 ltac:(apply DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.member_pending;cbn[DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.statements List.In];tauto)T45035.
 have Inner:Store.acc 45035%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by rewrite Alias Complete.
 have Twenty:=DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45020%num 45035%num 44995%num T45035 T44995(or_introl Inner)N45020.
 have[_ Eleven]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N45011 erefl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Eleven. cbn[LoFirrtl.type_of_fexpr]in Eleven. rewrite T45020 T45019 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref G Twenty in Eleven.
 have Out11:Store.acc 45011%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by exact Eleven.
 have[_ Out]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N44983 erefl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Out. cbn[LoFirrtl.type_of_fexpr]in Out. rewrite T45011 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Out11 in Out.
 have Result:Store.acc 44983%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { destruct(is_zero(Store.acc 45010%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Out. }
 have Final:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41741%num 44983%num 1
 ltac:(apply DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.member_pending;cbn[DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.statements List.In];tauto)T41741.
 by rewrite Final Result.
Qed.
End Actual.
Theorem complete_consumes {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 41741%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 intros FU Live Complete.
 have T7967:TE.vtyp 7967%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by typ.
 have T8009:TE.vtyp 8009%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T41741:TE.vtyp 41741%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T41740:TE.vtyp 41740%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T8318:TE.vtyp 8318%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T7952:TE.vtyp 7952%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have N41752:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41752%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (7967%num)))) ltac:(member).
 have [T41752 E41752]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ N41752 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41752, E41752.
 rewrite ?T7967 ?T8009 ?T41741 ?T41740 ?T8318 ?T7952 in T41752, E41752.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E41752.
 cbn [LoFirrtl.type_of_fexpr] in E41752. rewrite T7967 FU in E41752.
 have Z41752:Store.acc 41752%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by exact E41752.
 have N41753:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41753%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (7967%num)))) ltac:(member).
 have [T41753 E41753]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ N41753 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41753, E41753.
 rewrite ?T7967 ?T8009 ?T41741 ?T41740 ?T8318 ?T7952 ?T41752 in T41753, E41753.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E41753.
 cbn [LoFirrtl.type_of_fexpr] in E41753. rewrite T7967 FU in E41753.
 have Z41753:Store.acc 41753%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] by exact E41753.
 have N41751:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41751%num ((@Emux VarOrder.T (@Eref VarOrder.T (41753%num)) (@Eref VarOrder.T (41741%num)) (@Econst VarOrder.T (Fuint 1) [:: true]))) ltac:(member).
 have [T41751 E41751]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ N41751 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41751, E41751.
 rewrite ?T7967 ?T8009 ?T41741 ?T41740 ?T8318 ?T7952 ?T41752 ?T41753 in T41751, E41751.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E41751. cbn [LoFirrtl.type_of_fexpr] in E41751.
 rewrite T41741 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Z41753 Complete in E41751.
 have Z41751:Store.acc 41751%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] by exact E41751.
 have N41750:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41750%num ((@Emux VarOrder.T (@Eref VarOrder.T (41752%num)) (@Eref VarOrder.T (41740%num)) (@Eref VarOrder.T (41751%num)))) ltac:(member).
 have [T41750 E41750]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ N41750 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41750, E41750.
 rewrite ?T7967 ?T8009 ?T41741 ?T41740 ?T8318 ?T7952 ?T41752 ?T41753 ?T41751 in T41750, E41750.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E41750. cbn [LoFirrtl.type_of_fexpr] in E41750.
 rewrite T41740 T41751 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Z41752 Z41751 in E41750.
 have Z41750:Store.acc 41750%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] by exact E41750.
 have N41702:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41702%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 8009%num)(@Eref VarOrder.T 41750%num))ltac:(member).
 have[_ E41702]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N41702 erefl.
 rewrite value_binary in E41702. cbn[LoFirrtl.type_of_fexpr]in E41702. rewrite T8009 T41750 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Live Z41750 in E41702.
 have Out:Store.acc 41702%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by exact E41702.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8318%num 41702%num 1 ltac:(member)T8318.
 have ReadyNode:=DUTIssueCaptureProgress.ICP.member_pending (lo_module_0_stmt_55863) ltac:(cbn[DUTIssueCaptureProgress.ICP.statements List.In];tauto).
 have[word[Value Ready]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 7952%num(@Econst VarOrder.T(Fuint 1)[::true])ReadyNode.
 change(Some[::true]=Some word)in Value. have Same:=Some_inj Value. subst word. rewrite T7952 in Ready.
 have Done:Store.acc 8318%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by rewrite Alias Out.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8256%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 8318%num)(@Eref VarOrder.T 7952%num))ltac:(member).
 have[_ Result]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node erefl.
 rewrite value_binary in Result. cbn[LoFirrtl.type_of_fexpr]in Result. rewrite T8318 T7952 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Done Ready in Result. exact Result.
Qed.
Theorem complete_token_consumes {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)tokens id :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->Store.acc 41741%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> [EX[WB Checker]] Slot FU Complete.
 have Alias:Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7680%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply(EXValidFields.EXValidFields.control_reference view);
   [cbn[EXValidBindings.EXValidBindings.control_equation_statements List.In];tauto|cbn[EXValidBindings.EXValidBindings.control_frontier List.In];tauto]. }
 have Width:size(Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[bit Word]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width.
 have Live:Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { destruct bit;first exact Word. unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in EX. rewrite Slot in EX. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied]in EX. rewrite Word in EX. discriminate EX. }
 exact(complete_consumes view FU Live Complete).
Qed.
Print Assumptions idle_inner_complete.
Print Assumptions complete_token_consumes.
End DUTLSUCompleteConsume.
