From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ActualRegisterLane DUTLSUOuterCompletionBindings DUTLSUOuterCompletionTypes BooleanNodeZero BooleanNodeInactive ParameterizedRFTransitionCone.
Module DUTLSUOuterCompletion.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.member_pending;cbn[DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.statements List.In];tauto.
Ltac typ:=apply DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.wire_type;cbn[DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.wires List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem idle_incomplete :Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 Store.acc 44996%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 45257%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 41741%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Idle NoSC PF Read Write Incomplete.
 have T44938:TE.vtyp 44938%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by typ.
 have T41561:TE.vtyp 41561%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T41526:TE.vtyp 41526%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T41523:TE.vtyp 41523%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T44972:TE.vtyp 44972%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T44971:TE.vtyp 44971%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T45035:TE.vtyp 45035%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T41573:TE.vtyp 41573%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T41741:TE.vtyp 41741%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T44952:TE.vtyp 44952%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T45019:TE.vtyp 45019%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.node_type. cbn[DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.targets List.In];tauto. }
 have T45155:TE.vtyp 45155%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.node_type. cbn[DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.targets List.In];tauto. }
 have T44996:TE.vtyp 44996%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.node_type. cbn[DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.targets List.In];tauto. }
 have T44995:TE.vtyp 44995%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.node_type. cbn[DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.targets List.In];tauto. }
 have T45020:TE.vtyp 45020%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.node_type. cbn[DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.targets List.In];tauto. }
 have T45011:TE.vtyp 45011%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.node_type. cbn[DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.targets List.In];tauto. }
 have T45014:TE.vtyp 45014%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.node_type. cbn[DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.targets List.In];tauto. }
 have T45013:TE.vtyp 45013%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.node_type. cbn[DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.targets List.In];tauto. }
 have T45010:TE.vtyp 45010%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.node_type. cbn[DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.targets List.In];tauto. }
 have T44983:TE.vtyp 44983%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.node_type. cbn[DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.targets List.In];tauto. }
 have T44911:TE.vtyp 44911%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.node_type. cbn[DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.targets List.In];tauto. }
 have A45035:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 45035%num 45257%num 1 ltac:(member)ltac:(typ).
 have A41526:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41526%num 44972%num 1 ltac:(member)ltac:(typ).
 have A41523:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41523%num 44971%num 1 ltac:(member)ltac:(typ).
 have A41741:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41741%num 44983%num 1 ltac:(member)ltac:(typ).
 have N44911:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44911%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (44938%num))))ltac:(member).
 have [_ E44911]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N44911 erefl.
 rewrite ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E44911.
 cbn[LoFirrtl.type_of_fexpr]in E44911.
 rewrite ?T44938 ?T41561 ?T41526 ?T41523 ?T44972 ?T44971 ?T45035 ?T41573 ?T41741 ?T44952 ?T45019 ?T45155 ?T44996 ?T44995 ?T45020 ?T45011 ?T45014 ?T45013 ?T45010 ?T44983 ?T44911 in E44911.
 have N44995:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44995%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45155%num)) (@Eref VarOrder.T (44996%num))))ltac:(member).
 have [_ E44995]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N44995 erefl.
 rewrite ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E44995.
 cbn[LoFirrtl.type_of_fexpr]in E44995.
 rewrite ?T44938 ?T41561 ?T41526 ?T41523 ?T44972 ?T44971 ?T45035 ?T41573 ?T41741 ?T44952 ?T45019 ?T45155 ?T44996 ?T44995 ?T45020 ?T45011 ?T45014 ?T45013 ?T45010 ?T44983 ?T44911 in E44995.
 have N45020:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45020%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45035%num)) (@Eref VarOrder.T (44995%num))))ltac:(member).
 have [_ E45020]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N45020 erefl.
 rewrite ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E45020.
 cbn[LoFirrtl.type_of_fexpr]in E45020.
 rewrite ?T44938 ?T41561 ?T41526 ?T41523 ?T44972 ?T44971 ?T45035 ?T41573 ?T41741 ?T44952 ?T45019 ?T45155 ?T44996 ?T44995 ?T45020 ?T45011 ?T45014 ?T45013 ?T45010 ?T44983 ?T44911 in E45020.
 have N45011:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45011%num((@Emux VarOrder.T (@Eref VarOrder.T (44911%num)) (@Eref VarOrder.T (45020%num)) (@Eref VarOrder.T (45019%num))))ltac:(member).
 have [_ E45011]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N45011 erefl.
 rewrite ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E45011.
 cbn[LoFirrtl.type_of_fexpr]in E45011.
 rewrite ?T44938 ?T41561 ?T41526 ?T41523 ?T44972 ?T44971 ?T45035 ?T41573 ?T41741 ?T44952 ?T45019 ?T45155 ?T44996 ?T44995 ?T45020 ?T45011 ?T45014 ?T45013 ?T45010 ?T44983 ?T44911 in E45011.
 have N45014:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45014%num((@Eref VarOrder.T (41561%num)))ltac:(member).
 have [_ E45014]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N45014 erefl.
 rewrite ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E45014.
 cbn[LoFirrtl.type_of_fexpr]in E45014.
 rewrite ?T44938 ?T41561 ?T41526 ?T41523 ?T44972 ?T44971 ?T45035 ?T41573 ?T41741 ?T44952 ?T45019 ?T45155 ?T44996 ?T44995 ?T45020 ?T45011 ?T45014 ?T45013 ?T45010 ?T44983 ?T44911 in E45014.
 have N45013:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45013%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45014%num)) (@Eref VarOrder.T (41526%num))))ltac:(member).
 have [_ E45013]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N45013 erefl.
 rewrite ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E45013.
 cbn[LoFirrtl.type_of_fexpr]in E45013.
 rewrite ?T44938 ?T41561 ?T41526 ?T41523 ?T44972 ?T44971 ?T45035 ?T41573 ?T41741 ?T44952 ?T45019 ?T45155 ?T44996 ?T44995 ?T45020 ?T45011 ?T45014 ?T45013 ?T45010 ?T44983 ?T44911 in E45013.
 have N45010:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45010%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45013%num)) (@Eref VarOrder.T (41523%num))))ltac:(member).
 have [_ E45010]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N45010 erefl.
 rewrite ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E45010.
 cbn[LoFirrtl.type_of_fexpr]in E45010.
 rewrite ?T44938 ?T41561 ?T41526 ?T41523 ?T44972 ?T44971 ?T45035 ?T41573 ?T41741 ?T44952 ?T45019 ?T45155 ?T44996 ?T44995 ?T45020 ?T45011 ?T45014 ?T45013 ?T45010 ?T44983 ?T44911 in E45010.
 have N44983:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44983%num((@Emux VarOrder.T (@Eref VarOrder.T (45010%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (45011%num))))ltac:(member).
 have [_ E44983]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N44983 erefl.
 rewrite ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E44983.
 cbn[LoFirrtl.type_of_fexpr]in E44983.
 rewrite ?T44938 ?T41561 ?T41526 ?T41523 ?T44972 ?T44971 ?T45035 ?T41573 ?T41741 ?T44952 ?T45019 ?T45155 ?T44996 ?T44995 ?T45020 ?T45011 ?T45014 ?T45013 ?T45010 ?T44983 ?T44911 in E44983.
 rewrite Idle in E44911. have G:Store.acc 44911%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by exact E44911.
 rewrite NoSC in E44995.
 have SC:Store.acc 44995%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { have Zero:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)44995%num 45155%num 44996%num T45155 T44996(or_intror NoSC)N44995. exact Zero. }
 rewrite Read in A41526. rewrite Write in A41523. rewrite Incomplete in A45035.
 rewrite A45035 SC in E45020. have Twenty:Store.acc 45020%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by exact E45020.
 rewrite G Twenty in E45011. have Eleven:Store.acc 45011%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by exact E45011.
 rewrite PF in E45014. have Fourteen:Store.acc 45014%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by exact E45014.
 rewrite Fourteen A41526 in E45013. have Thirteen:Store.acc 45013%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by exact E45013.
 rewrite Thirteen A41523 in E45010. have Ten:Store.acc 45010%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by exact E45010.
 rewrite Ten Eleven in E44983. have Out:Store.acc 44983%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by exact E44983.
 rewrite A41741 Out. reflexivity.
Qed.
End Actual.
Print Assumptions idle_incomplete.
End DUTLSUOuterCompletion.
