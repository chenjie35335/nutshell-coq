From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane CSRSretSelectionBindings NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone LoExpressionFacts.
Module CSRSretSelectionGates.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id typ :
 List.In (id,typ) CSRSretSelectionBindings.CSRSretSelectionBindings.fields -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=CSRSretSelectionBindings.CSRSretSelectionBindings.canonical_fields. unfold CSRSretSelectionBindings.CSRSretSelectionBindings.checked_fields in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Lemma fit_band_bit word bit :
 LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) word [::bit])=
 if bit then LoCircuit.LoCircuit.fit (Fuint 1) word else [::false].
Proof.
 rewrite /LoFirrtl.ebinop_op /= !zext0.
 case:word=>[|b bs];first by case:bit.
 rewrite /andB /lift0 lift_cons.
 unfold LoCircuit.LoCircuit.fit. cbn [sizeof_fgtyp].
 by rewrite /= /zext /= !take0;case:bit;case:b.
Qed.
Theorem actual_gates {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) fault :
 Store.acc (41539%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 7 ->
 Store.acc (43683%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=(if fault then zeros 12 else from_N 12 258) ->
 Store.acc (41494%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
 Store.acc (43117%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
 Store.acc (43119%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::~~fault] /\
 Store.acc (42818%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
 Store.acc (42916%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=(if fault then [::false] else LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (41543%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))) /\
 Store.acc (42680%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit (Fuint 1) (andB (LoCircuit.LoCircuit.fit (Fuint 1) (orB (Store.acc (42038%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) (Store.acc (42657%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) (Store.acc (41496%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))).
Proof.
 move=>Function Address.
 pose te:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have T41539:=field_type view (41539%num) (Fuint 7) ltac:(unfold CSRSretSelectionBindings.CSRSretSelectionBindings.fields;do 0 right;left;reflexivity).
 have T41494:=field_type view (41494%num) (Fuint 1) ltac:(unfold CSRSretSelectionBindings.CSRSretSelectionBindings.fields;do 1 right;left;reflexivity).
 have T41543:=field_type view (41543%num) (Fuint 1) ltac:(unfold CSRSretSelectionBindings.CSRSretSelectionBindings.fields;do 2 right;left;reflexivity).
 have T41496:=field_type view (41496%num) (Fuint 1) ltac:(unfold CSRSretSelectionBindings.CSRSretSelectionBindings.fields;do 3 right;left;reflexivity).
 have E41494:Store.acc (41494%num) store=[::false].
 { have [word [Value Conn]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (41494%num) _ ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;unfold CSRSretSelectionBindings.CSRSretSelectionBindings.statements;do 1 right;left;reflexivity).
   change (Some [::false]=Some word) in Value. have Word:=Some_inj Value. rewrite -Word in Conn.
   change (Store.acc (41494%num) store=LoCircuit.LoCircuit.fit (TE.vtyp (41494%num) te) [::false]) in Conn.
   by rewrite T41494 in Conn. }
 have Node43683:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43683%num) _ ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;unfold CSRSretSelectionBindings.CSRSretSelectionBindings.statements;do 0 right;left;reflexivity).
 have [T43683 E43683]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43683%num) _ Node43683 Logic.eq_refl.
 change (TE.vtyp (43683%num) te=Fuint 12) in T43683.
 have Node42657:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (42657%num) _ ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;unfold CSRSretSelectionBindings.CSRSretSelectionBindings.statements;do 4 right;left;reflexivity).
 have [T42657 E42657]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (42657%num) _ Node42657 Logic.eq_refl.
 change (TE.vtyp (42657%num) te=Fuint 1) in T42657.
 have Node42038:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (42038%num) _ ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;unfold CSRSretSelectionBindings.CSRSretSelectionBindings.statements;do 5 right;left;reflexivity).
 have [T42038 E42038]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (42038%num) _ Node42038 Logic.eq_refl.
 change (TE.vtyp (42038%num) te=Fuint 1) in T42038.
 have Node43687:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43687%num) _ ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;unfold CSRSretSelectionBindings.CSRSretSelectionBindings.statements;do 6 right;left;reflexivity).
 have [T43687 E43687]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43687%num) _ Node43687 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E43687. cbn [LoFirrtl.type_of_fexpr] in T43687,E43687.
 rewrite T43683 in T43687,E43687.
 change (TE.vtyp (43687%num) te=Fuint 1) in T43687.
 have Node43686:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43686%num) _ ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;unfold CSRSretSelectionBindings.CSRSretSelectionBindings.statements;do 7 right;left;reflexivity).
 have [T43686 E43686]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43686%num) _ Node43686 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E43686. cbn [LoFirrtl.type_of_fexpr] in T43686,E43686.
 rewrite T41539 in T43686,E43686.
 change (TE.vtyp (43686%num) te=Fuint 1) in T43686.
 have Node43685:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43685%num) _ ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;unfold CSRSretSelectionBindings.CSRSretSelectionBindings.statements;do 8 right;left;reflexivity).
 have [T43685 E43685]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43685%num) _ Node43685 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E43685. cbn [LoFirrtl.type_of_fexpr] in T43685,E43685.
 rewrite T43687 T43686 in T43685,E43685.
 change (TE.vtyp (43685%num) te=Fuint 1) in T43685.
 have Node43684:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43684%num) _ ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;unfold CSRSretSelectionBindings.CSRSretSelectionBindings.statements;do 9 right;left;reflexivity).
 have [T43684 E43684]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43684%num) _ Node43684 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E43684. cbn [LoFirrtl.type_of_fexpr] in T43684,E43684.
 rewrite T41494 in T43684,E43684.
 change (TE.vtyp (43684%num) te=Fuint 1) in T43684.
 have Node43119:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43119%num) _ ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;unfold CSRSretSelectionBindings.CSRSretSelectionBindings.statements;do 10 right;left;reflexivity).
 have [T43119 E43119]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43119%num) _ Node43119 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E43119. cbn [LoFirrtl.type_of_fexpr] in T43119,E43119.
 rewrite T43685 T43684 in T43119,E43119.
 change (TE.vtyp (43119%num) te=Fuint 1) in T43119.
 have Node43682:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43682%num) _ ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;unfold CSRSretSelectionBindings.CSRSretSelectionBindings.statements;do 11 right;left;reflexivity).
 have [T43682 E43682]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43682%num) _ Node43682 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E43682. cbn [LoFirrtl.type_of_fexpr] in T43682,E43682.
 rewrite T43683 in T43682,E43682.
 change (TE.vtyp (43682%num) te=Fuint 1) in T43682.
 have Node43681:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43681%num) _ ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;unfold CSRSretSelectionBindings.CSRSretSelectionBindings.statements;do 12 right;left;reflexivity).
 have [T43681 E43681]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43681%num) _ Node43681 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E43681. cbn [LoFirrtl.type_of_fexpr] in T43681,E43681.
 rewrite T41539 in T43681,E43681.
 change (TE.vtyp (43681%num) te=Fuint 1) in T43681.
 have Node43680:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43680%num) _ ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;unfold CSRSretSelectionBindings.CSRSretSelectionBindings.statements;do 13 right;left;reflexivity).
 have [T43680 E43680]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43680%num) _ Node43680 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E43680. cbn [LoFirrtl.type_of_fexpr] in T43680,E43680.
 rewrite T43682 T43681 in T43680,E43680.
 change (TE.vtyp (43680%num) te=Fuint 1) in T43680.
 have Node43679:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43679%num) _ ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;unfold CSRSretSelectionBindings.CSRSretSelectionBindings.statements;do 14 right;left;reflexivity).
 have [T43679 E43679]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43679%num) _ Node43679 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E43679. cbn [LoFirrtl.type_of_fexpr] in T43679,E43679.
 rewrite T41494 in T43679,E43679.
 change (TE.vtyp (43679%num) te=Fuint 1) in T43679.
 have Node43117:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43117%num) _ ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;unfold CSRSretSelectionBindings.CSRSretSelectionBindings.statements;do 15 right;left;reflexivity).
 have [T43117 E43117]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43117%num) _ Node43117 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E43117. cbn [LoFirrtl.type_of_fexpr] in T43117,E43117.
 rewrite T43680 T43679 in T43117,E43117.
 change (TE.vtyp (43117%num) te=Fuint 1) in T43117.
 have Node42818:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (42818%num) _ ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;unfold CSRSretSelectionBindings.CSRSretSelectionBindings.statements;do 16 right;left;reflexivity).
 have [T42818 E42818]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (42818%num) _ Node42818 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E42818. cbn [LoFirrtl.type_of_fexpr] in T42818,E42818.
 rewrite T41543 T43117 in T42818,E42818.
 change (TE.vtyp (42818%num) te=Fuint 1) in T42818.
 have Node42916:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (42916%num) _ ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;unfold CSRSretSelectionBindings.CSRSretSelectionBindings.statements;do 17 right;left;reflexivity).
 have [T42916 E42916]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (42916%num) _ Node42916 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E42916. cbn [LoFirrtl.type_of_fexpr] in T42916,E42916.
 rewrite T41543 T43119 in T42916,E42916.
 change (TE.vtyp (42916%num) te=Fuint 1) in T42916.
 have Node43246:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43246%num) _ ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;unfold CSRSretSelectionBindings.CSRSretSelectionBindings.statements;do 18 right;left;reflexivity).
 have [T43246 E43246]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43246%num) _ Node43246 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E43246. cbn [LoFirrtl.type_of_fexpr] in T43246,E43246.
 rewrite T42038 T42657 in T43246,E43246.
 change (TE.vtyp (43246%num) te=Fuint 1) in T43246.
 have Node42680:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (42680%num) _ ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;unfold CSRSretSelectionBindings.CSRSretSelectionBindings.statements;do 19 right;left;reflexivity).
 have [T42680 E42680]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (42680%num) _ Node42680 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E42680. cbn [LoFirrtl.type_of_fexpr] in T42680,E42680.
 rewrite T43246 T41496 in T42680,E42680.
 change (TE.vtyp (42680%num) te=Fuint 1) in T42680.
 have G43119:Store.acc (43119%num) store=[::~~fault].
 { rewrite E43119 E43685 E43687 E43686 E43684 Function Address E41494. destruct fault;reflexivity. }
 have G43117:Store.acc (43117%num) store=[::false].
 { rewrite E43117 E43680 E43682 E43681 E43679 Function Address E41494. destruct fault;reflexivity. }
 have G42818:Store.acc (42818%num) store=[::false].
 { rewrite E42818 G43117. exact (fit_band_bit _ false). }
 have G42916:Store.acc (42916%num) store=(if fault then [::false] else LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (41543%num) store)).
 { rewrite E42916 G43119 fit_band_bit. destruct fault;reflexivity. }
 repeat split;try assumption.
 rewrite E42680 E43246 /LoFirrtl.ebinop_op /= ?zext0. reflexivity.
Qed.
Print Assumptions actual_gates.
End CSRSretSelectionGates.
