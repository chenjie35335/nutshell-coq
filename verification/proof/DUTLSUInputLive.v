From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTLSUInputBindings RFWriteCone LoExpressionFacts EXValidFields EXValidBindings EXWBCheckerTokenStep MemoryQueueStateCarry DUTAdd64Cone.
Module DUTLSUInputLive.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac input_member := apply DUTLSUInputBindings.DUTLSUInputBindings.member_pending;
 cbn [DUTLSUInputBindings.DUTLSUInputBindings.statements List.In]; tauto.
Ltac input_type := apply DUTLSUInputBindings.DUTLSUInputBindings.wire_type;
 cbn [DUTLSUInputBindings.DUTLSUInputBindings.wires List.In]; tauto.
Lemma value_constant typ word store te :
 LoCircuit.LoCircuit.value (@Econst VarOrder.T typ word) store te =
 match typ with Fuint width => zext (width-size word) word
 | Fsint width => sext (width-size word) word | _ => word end.
Proof. destruct typ; reflexivity. Qed.
Theorem live_lsu_ex_is_input choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (7967%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 1 ->
 Store.acc (8009%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true] ->
 Store.acc (7951%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] ->
 Store.acc (41573%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true].
Proof.
 move=> FU Live Flush.
 have T7967:TE.vtyp (7967%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by input_type.
 have T8009:TE.vtyp (8009%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by input_type.
 have T7951:TE.vtyp (7951%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by input_type.
 have T41573:TE.vtyp (41573%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by input_type.
 have [T41820 E41820] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41820%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7967%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) ltac:(input_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41820.
 rewrite ?T7967 ?T8009 ?T7951 ?T41573 in T41820.
 rewrite ?value_binary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E41820.
 cbn [LoFirrtl.type_of_fexpr] in E41820.
 rewrite ?T7967 ?T8009 ?T7951 ?T41573 ?FU ?Live ?Flush  in E41820.
 have [T41819 E41819] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41819%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41820%num)) (@Eref VarOrder.T (8009%num))) ltac:(input_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41819.
 rewrite ?T7967 ?T8009 ?T7951 ?T41573 ?T41820 in T41819.
 rewrite ?value_binary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E41819.
 cbn [LoFirrtl.type_of_fexpr] in E41819.
 rewrite ?T7967 ?T8009 ?T7951 ?T41573 ?T41820 ?FU ?Live ?Flush ?E41820 in E41819.
 have [T41818 E41818] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41818%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7951%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(input_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41818.
 rewrite ?T7967 ?T8009 ?T7951 ?T41573 ?T41820 ?T41819 in T41818.
 rewrite ?value_binary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E41818.
 cbn [LoFirrtl.type_of_fexpr] in E41818.
 rewrite ?T7967 ?T8009 ?T7951 ?T41573 ?T41820 ?T41819 ?FU ?Live ?Flush ?E41820 ?E41819 in E41818.
 have [T41792 E41792] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41792%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41819%num)) (@Eref VarOrder.T (41818%num))) ltac:(input_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41792.
 rewrite ?T7967 ?T8009 ?T7951 ?T41573 ?T41820 ?T41819 ?T41818 in T41792.
 rewrite ?value_binary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E41792.
 cbn [LoFirrtl.type_of_fexpr] in E41792.
 rewrite ?T7967 ?T8009 ?T7951 ?T41573 ?T41820 ?T41819 ?T41818 ?FU ?Live ?Flush ?E41820 ?E41819 ?E41818 in E41792.
 have [T41572 E41572] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41572%num) (@Eref VarOrder.T (41792%num)) ltac:(input_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41572.
 rewrite ?T7967 ?T8009 ?T7951 ?T41573 ?T41820 ?T41819 ?T41818 ?T41792 in T41572.
 rewrite ?value_binary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E41572.
 cbn [LoFirrtl.type_of_fexpr] in E41572.
 rewrite ?T7967 ?T8009 ?T7951 ?T41573 ?T41820 ?T41819 ?T41818 ?T41792 ?FU ?Live ?Flush ?E41820 ?E41819 ?E41818 ?E41792 in E41572.
 have Output := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (41573%num) (41572%num) 1 ltac:(input_member) T41573.
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in Output.
 rewrite E41572 in Output.
 cbn in Output. rewrite ?andbF in Output. exact Output.
Qed.

Theorem same_slot_is_lsu_input choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) tokens id :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))tokens ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 Store.acc 7967%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 1 ->
 Store.acc 7951%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] ->
 Store.acc 41573%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true].
Proof.
 move=> [EX[WB Checker]] Slot FU Flush.
 have Alias:Store.acc 8009%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7680%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
 { apply(EXValidFields.EXValidFields.control_reference view);
   [cbn[EXValidBindings.EXValidBindings.control_equation_statements List.In];tauto|
    cbn[EXValidBindings.EXValidBindings.control_frontier List.In];tauto]. }
 have Size:size(Store.acc 8009%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))= 1 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[bit Word]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Size.
 have Observed:Store.acc 8009%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::EXWBCheckerTokenStep.EXWBCheckerTokenStep.active(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))8009%num].
 { unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.active. rewrite Word. by destruct bit. }
 rewrite Slot in EX. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied]in EX.
 have Live:EXWBCheckerTokenStep.EXWBCheckerTokenStep.active(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))8009%num=true by rewrite -EX.
 have Actual:Store.acc 8009%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]by rewrite Observed Live.
 exact(live_lsu_ex_is_input choices phase previous inputs states view FU Actual Flush).
Qed.
Print Assumptions live_lsu_ex_is_input.
Print Assumptions same_slot_is_lsu_input.
End DUTLSUInputLive.
