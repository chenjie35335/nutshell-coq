From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone.
Lemma wbu_alu_valid_lane choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55734 ->
 TE.vtyp (7879%num) te = Fuint 3 ->
 TE.vtyp (7863%num) te = Fuint 64 ->
 Store.acc (7879%num) store = from_nat 3 0 ->
 Store.acc (8626%num) store = DAC.fit (Fuint 64) (Store.acc (7863%num) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LaneType Selected.
 cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
 rewrite SelectorType Selected in Value.
 have Equal : Store.acc (7863%num) store = word := Some_inj Value.
 subst word. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LaneType in Sink.
Qed.
Print Assumptions wbu_alu_valid_lane.

Lemma wbu_alu_mux_55735 choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55735 ->
 TE.vtyp (7879%num) te = Fuint 3 ->
 TE.vtyp (7862%num) te = Fuint 64 ->
 TE.vtyp (8626%num) te = Fuint 64 ->
 Store.acc (7879%num) store = from_nat 3 0 ->
 Store.acc (8625%num) store = DAC.fit (Fuint 64) (Store.acc (8626%num) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
 rewrite SelectorType Selected LeftType RightType in Value.
 change (Some (zext 0 (Store.acc (8626%num) store)) = Some word) in Value.
 rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.
Print Assumptions wbu_alu_mux_55735.

Lemma wbu_alu_mux_55736 choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55736 ->
 TE.vtyp (7879%num) te = Fuint 3 ->
 TE.vtyp (7861%num) te = Fuint 64 ->
 TE.vtyp (8625%num) te = Fuint 64 ->
 Store.acc (7879%num) store = from_nat 3 0 ->
 Store.acc (8624%num) store = DAC.fit (Fuint 64) (Store.acc (8625%num) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
 rewrite SelectorType Selected LeftType RightType in Value.
 change (Some (zext 0 (Store.acc (8625%num) store)) = Some word) in Value.
 rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.
Print Assumptions wbu_alu_mux_55736.

Lemma wbu_alu_mux_55737 choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55737 ->
 TE.vtyp (7879%num) te = Fuint 3 ->
 TE.vtyp (7860%num) te = Fuint 64 ->
 TE.vtyp (8624%num) te = Fuint 64 ->
 Store.acc (7879%num) store = from_nat 3 0 ->
 Store.acc (8623%num) store = DAC.fit (Fuint 64) (Store.acc (8624%num) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
 rewrite SelectorType Selected LeftType RightType in Value.
 change (Some (zext 0 (Store.acc (8624%num) store)) = Some word) in Value.
 rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.
Print Assumptions wbu_alu_mux_55737.

Lemma wbu_alu_mux_55738 choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_55738 ->
 TE.vtyp (7879%num) te = Fuint 3 ->
 TE.vtyp (7859%num) te = Fuint 64 ->
 TE.vtyp (8623%num) te = Fuint 64 ->
 Store.acc (7879%num) store = from_nat 3 0 ->
 Store.acc (8612%num) store = DAC.fit (Fuint 64) (Store.acc (8623%num) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
 rewrite SelectorType Selected LeftType RightType in Value.
 change (Some (zext 0 (Store.acc (8623%num) store)) = Some word) in Value.
 rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.
Print Assumptions wbu_alu_mux_55738.

Lemma wbu_alu_selected_lane choices phase path te store :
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
 Store.acc (7879%num) store = from_nat 3 0 ->
 Store.acc (8612%num) store = DAC.fit (Fuint 64) (Store.acc (7863%num) store).
Proof.
 move=> SelectorType L0 L1 L2 L3 L4 E0 E1 E2 E3 E4 Selected.
 have T0 := proj1 E0. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T0. rewrite L0 in T0.
 have V0 := wbu_alu_valid_lane choices phase path te store E0 SelectorType L0 Selected.
 have T1 := proj1 E1. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T1. rewrite L1 T0 in T1.
 have V1 := wbu_alu_mux_55735 choices phase path te store E1 SelectorType L1 T0 Selected.
 have T2 := proj1 E2. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T2. rewrite L2 T1 in T2.
 have V2 := wbu_alu_mux_55736 choices phase path te store E2 SelectorType L2 T1 Selected.
 have T3 := proj1 E3. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T3. rewrite L3 T2 in T3.
 have V3 := wbu_alu_mux_55737 choices phase path te store E3 SelectorType L3 T2 Selected.
 have T4 := proj1 E4. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T4. rewrite L4 T3 in T4.
 have V4 := wbu_alu_mux_55738 choices phase path te store E4 SelectorType L4 T3 Selected.
 rewrite V4 V3 V2 V1 V0 !dut_fit_uint_low.
 repeat rewrite low_low; try reflexivity.
Qed.
Print Assumptions wbu_alu_selected_lane.
