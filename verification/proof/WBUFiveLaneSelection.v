From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 WBUFiveLaneBindings WBUFiveLaneCapture DUTAdd64Cone WBUALUSelection WBUALUWireFacts.
Module WBUFiveLaneSelection.



Local Opaque lo_module_0_stmts.
(* The invalid base lane is never replaced by zero. For non-ALU selectors,
   the first matching mux excludes that arbitrary fallback from the result. *)
Lemma mux_55735 l choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55735 ->
 TE.vtyp (7879%num) te = Fuint 3 ->
 TE.vtyp (7862%num) te = Fuint 64 ->
 TE.vtyp (8626%num) te = Fuint 64 ->
 Store.acc (7879%num) store = from_nat 3 (WBUFiveLaneBindings.WBUFiveLaneBindings.code l) ->
 Store.acc (8625%num) store = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
 (Store.acc (if WBUFiveLaneBindings.WBUFiveLaneBindings.code l == 1 then (7862%num) else (8626%num)) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 destruct l.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8626%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (7862%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8626%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8626%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8626%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.
Lemma mux_55736 l choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55736 ->
 TE.vtyp (7879%num) te = Fuint 3 ->
 TE.vtyp (7861%num) te = Fuint 64 ->
 TE.vtyp (8625%num) te = Fuint 64 ->
 Store.acc (7879%num) store = from_nat 3 (WBUFiveLaneBindings.WBUFiveLaneBindings.code l) ->
 Store.acc (8624%num) store = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
 (Store.acc (if WBUFiveLaneBindings.WBUFiveLaneBindings.code l == 2 then (7861%num) else (8625%num)) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 destruct l.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8625%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8625%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (7861%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8625%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8625%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.
Lemma mux_55737 l choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55737 ->
 TE.vtyp (7879%num) te = Fuint 3 ->
 TE.vtyp (7860%num) te = Fuint 64 ->
 TE.vtyp (8624%num) te = Fuint 64 ->
 Store.acc (7879%num) store = from_nat 3 (WBUFiveLaneBindings.WBUFiveLaneBindings.code l) ->
 Store.acc (8623%num) store = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
 (Store.acc (if WBUFiveLaneBindings.WBUFiveLaneBindings.code l == 3 then (7860%num) else (8624%num)) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 destruct l.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8624%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8624%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8624%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (7860%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8624%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.
Lemma mux_55738 l choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55738 ->
 TE.vtyp (7879%num) te = Fuint 3 ->
 TE.vtyp (7859%num) te = Fuint 64 ->
 TE.vtyp (8623%num) te = Fuint 64 ->
 Store.acc (7879%num) store = from_nat 3 (WBUFiveLaneBindings.WBUFiveLaneBindings.code l) ->
 Store.acc (8612%num) store = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
 (Store.acc (if WBUFiveLaneBindings.WBUFiveLaneBindings.code l == 4 then (7859%num) else (8623%num)) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 destruct l.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8623%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8623%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8623%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8623%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (7859%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.
Lemma selected_lane l choices phase path te store :
 TE.vtyp (7879%num) te = Fuint 3 ->
 TE.vtyp (7863%num) te = Fuint 64 ->
 TE.vtyp (7862%num) te = Fuint 64 ->
 TE.vtyp (7861%num) te = Fuint 64 ->
 TE.vtyp (7860%num) te = Fuint 64 ->
 TE.vtyp (7859%num) te = Fuint 64 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55734 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55735 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55736 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55737 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55738 ->
 Store.acc (7879%num) store = from_nat 3 (WBUFiveLaneBindings.WBUFiveLaneBindings.code l) ->
 TE.vtyp (8612%num) te = Fuint 64 /\
 Store.acc (8612%num) store = firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (WBUFiveLaneBindings.WBUFiveLaneBindings.observed_port l) store).
Proof.
 move=> SelectorType L0 L1 L2 L3 L4 E0 E1 E2 E3 E4 Selected.
 have T0 := proj1 E0. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T0. rewrite L0 in T0.
 have T1 := proj1 E1. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T1. rewrite L1 T0 in T1.
 have T2 := proj1 E2. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T2. rewrite L2 T1 in T2.
 have T3 := proj1 E3. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T3. rewrite L3 T2 in T3.
 have T4 := proj1 E4. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T4. rewrite L4 T3 in T4.
 split; first exact T4.
 have V1 := mux_55735 l choices phase path te store E1 SelectorType L1 T0 Selected.
 have V2 := mux_55736 l choices phase path te store E2 SelectorType L2 T1 Selected.
 have V3 := mux_55737 l choices phase path te store E3 SelectorType L3 T2 Selected.
 have V4 := mux_55738 l choices phase path te store E4 SelectorType L4 T3 Selected.
 destruct l.
 - exact (wbu_alu_selected_lane choices phase path te store
     SelectorType L0 L1 L2 L3 L4 E0 E1 E2 E3 E4 Selected).
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in V1,V2,V3,V4. cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.observed_port].
   rewrite V4 V3 V2 V1 !wbu_fit64_idempotent. reflexivity.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in V2,V3,V4. cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.observed_port].
   rewrite V4 V3 V2 !wbu_fit64_idempotent. reflexivity.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in V3,V4. cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.observed_port].
   rewrite V4 V3 !wbu_fit64_idempotent. reflexivity.
 - cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.code] in V4. cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.observed_port]. exact V4.
Qed.
Ltac field := apply WBUFiveLaneCapture.WBUFiveLaneCapture.field_type; cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.fields List.In]; tauto.
Ltac pending := apply WBUFiveLaneBindings.WBUFiveLaneBindings.pending; cbn [WBUFiveLaneBindings.WBUFiveLaneBindings.statements List.In]; tauto.
Theorem selected_data {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) l :
 Store.acc (7879%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = from_nat 3 (WBUFiveLaneBindings.WBUFiveLaneBindings.code l) ->
 Store.acc (8025%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (WBUFiveLaneBindings.WBUFiveLaneBindings.reg l) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Selected.
 have T7879 : TE.vtyp (7879%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 3 by field.
 have T7863 : TE.vtyp (7863%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 by field.
 have T7862 : TE.vtyp (7862%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 by field.
 have T7861 : TE.vtyp (7861%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 by field.
 have T7860 : TE.vtyp (7860%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 by field.
 have T7859 : TE.vtyp (7859%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 by field.
 have T8024 : TE.vtyp (8024%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 by field.
 have T8025 : TE.vtyp (8025%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 by field.
 have M55734 : List.In lo_module_0_stmt_55734 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) by pending.
 have E55734 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ M55734.
 have M55735 : List.In lo_module_0_stmt_55735 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) by pending.
 have E55735 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ M55735.
 have M55736 : List.In lo_module_0_stmt_55736 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) by pending.
 have E55736 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ M55736.
 have M55737 : List.In lo_module_0_stmt_55737 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) by pending.
 have E55737 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ M55737.
 have M55738 : List.In lo_module_0_stmt_55738 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) by pending.
 have E55738 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ M55738.
 have M55756 : List.In lo_module_0_stmt_55756 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) by pending.
 have E55756 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ M55756.
 have [T8612 SelectedLane] := selected_lane l choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) T7879 T7863 T7862 T7861 T7860 T7859
 E55734 E55735 E55736 E55737 E55738 Selected.
 have OutputNode := wbu_uint64_node_ref choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (8610%num) (8612%num) E55756 T8612.
 have M55866 : List.In lo_module_0_stmt_55866 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) by pending.
 have M56465 : List.In lo_module_0_stmt_56465 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) by pending.
 have V8024 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8024%num) (8610%num) 64 M55866 T8024.
 have V8025 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8025%num) (8024%num) 64 M56465 T8025.
 have LaneType := WBUFiveLaneCapture.WBUFiveLaneCapture.field_type view _ _ (WBUFiveLaneBindings.WBUFiveLaneBindings.observed_field l).
 have LaneAlias := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (WBUFiveLaneBindings.WBUFiveLaneBindings.observed_port l) (WBUFiveLaneBindings.WBUFiveLaneBindings.reg l) 64
 (WBUFiveLaneBindings.WBUFiveLaneBindings.observed_pending l) LaneType.
 rewrite V8025 V8024 OutputNode SelectedLane LaneAlias !wbu_fit64_idempotent. reflexivity.
Qed.
Print Assumptions selected_lane.
Print Assumptions selected_data.
End WBUFiveLaneSelection.
