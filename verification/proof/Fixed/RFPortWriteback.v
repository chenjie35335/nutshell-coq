From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import DUTAdd64Cone RFPortArithmetic RFPortLocalStep.
Module RFWriteback.
Inductive lane := AluLane | LsuLane | MduLane | CsrLane | MouLane.
Definition code (l:lane) : nat := match l with
 | AluLane => 0
 | LsuLane => 1
 | MduLane => 2
 | CsrLane => 3
 | MouLane => 4
 end.
Definition reg (l:lane) : VarOrder.T := match l with
 | AluLane => (7452%num)
 | LsuLane => (7450%num)
 | MduLane => (7448%num)
 | CsrLane => (7446%num)
 | MouLane => (7444%num)
 end.
Definition observed_port (l:lane) : VarOrder.T := match l with
 | AluLane => (8263%num)
 | LsuLane => (8262%num)
 | MduLane => (8261%num)
 | CsrLane => (8260%num)
 | MouLane => (8259%num)
 end.
Lemma wbu_alu_valid_lane choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92702 ->
 TE.vtyp (8279%num) te = Fuint 3 ->
 TE.vtyp (8263%num) te = Fuint 64 ->
 Store.acc (8279%num) store = from_nat 3 0 ->
 Store.acc (9632%num) store = DAC.fit (Fuint 64) (Store.acc (8263%num) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LaneType Selected.
 cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
 rewrite SelectorType Selected in Value.
 have Equal : Store.acc (8263%num) store = word := Some_inj Value.
 subst word. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LaneType in Sink.
Qed.

Lemma wbu_alu_mux_92685 choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92703 ->
 TE.vtyp (8279%num) te = Fuint 3 ->
 TE.vtyp (8262%num) te = Fuint 64 ->
 TE.vtyp (9632%num) te = Fuint 64 ->
 Store.acc (8279%num) store = from_nat 3 0 ->
 Store.acc (9631%num) store = DAC.fit (Fuint 64) (Store.acc (9632%num) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
 rewrite SelectorType Selected LeftType RightType in Value.
 change (Some (zext 0 (Store.acc (9632%num) store)) = Some word) in Value.
 rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.

Lemma wbu_alu_mux_92686 choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92704 ->
 TE.vtyp (8279%num) te = Fuint 3 ->
 TE.vtyp (8261%num) te = Fuint 64 ->
 TE.vtyp (9631%num) te = Fuint 64 ->
 Store.acc (8279%num) store = from_nat 3 0 ->
 Store.acc (9630%num) store = DAC.fit (Fuint 64) (Store.acc (9631%num) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
 rewrite SelectorType Selected LeftType RightType in Value.
 change (Some (zext 0 (Store.acc (9631%num) store)) = Some word) in Value.
 rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.

Lemma wbu_alu_mux_92687 choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92705 ->
 TE.vtyp (8279%num) te = Fuint 3 ->
 TE.vtyp (8260%num) te = Fuint 64 ->
 TE.vtyp (9630%num) te = Fuint 64 ->
 Store.acc (8279%num) store = from_nat 3 0 ->
 Store.acc (9629%num) store = DAC.fit (Fuint 64) (Store.acc (9630%num) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
 rewrite SelectorType Selected LeftType RightType in Value.
 change (Some (zext 0 (Store.acc (9630%num) store)) = Some word) in Value.
 rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.

Lemma wbu_alu_mux_92688 choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92706 ->
 TE.vtyp (8279%num) te = Fuint 3 ->
 TE.vtyp (8259%num) te = Fuint 64 ->
 TE.vtyp (9629%num) te = Fuint 64 ->
 Store.acc (8279%num) store = from_nat 3 0 ->
 Store.acc (9614%num) store = DAC.fit (Fuint 64) (Store.acc (9629%num) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
 rewrite SelectorType Selected LeftType RightType in Value.
 change (Some (zext 0 (Store.acc (9629%num) store)) = Some word) in Value.
 rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.

Lemma wbu_alu_selected_lane choices phase path te store :
 TE.vtyp (8279%num) te = Fuint 3 ->
 TE.vtyp (8263%num) te = Fuint 64 ->
 TE.vtyp (8262%num) te = Fuint 64 ->
 TE.vtyp (8261%num) te = Fuint 64 ->
 TE.vtyp (8260%num) te = Fuint 64 ->
 TE.vtyp (8259%num) te = Fuint 64 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92702 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92703 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92704 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92705 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92706 ->
 Store.acc (8279%num) store = from_nat 3 0 ->
 Store.acc (9614%num) store = DAC.fit (Fuint 64) (Store.acc (8263%num) store).
Proof.
 move=> SelectorType L0 L1 L2 L3 L4 E0 E1 E2 E3 E4 Selected.
 have T0 := proj1 E0. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T0. rewrite L0 in T0.
 have V0 := wbu_alu_valid_lane choices phase path te store E0 SelectorType L0 Selected.
 have T1 := proj1 E1. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T1. rewrite L1 T0 in T1.
 have V1 := wbu_alu_mux_92685 choices phase path te store E1 SelectorType L1 T0 Selected.
 have T2 := proj1 E2. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T2. rewrite L2 T1 in T2.
 have V2 := wbu_alu_mux_92686 choices phase path te store E2 SelectorType L2 T1 Selected.
 have T3 := proj1 E3. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T3. rewrite L3 T2 in T3.
 have V3 := wbu_alu_mux_92687 choices phase path te store E3 SelectorType L3 T2 Selected.
 have T4 := proj1 E4. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T4. rewrite L4 T3 in T4.
 have V4 := wbu_alu_mux_92688 choices phase path te store E4 SelectorType L4 T3 Selected.
 rewrite V4 V3 V2 V1 V0 !dut_fit_uint_low.
 repeat rewrite low_low; try reflexivity.
Qed.
(* The invalid base lane is never replaced by zero. For non-ALU selectors,
   the first matching mux excludes that arbitrary fallback from the result. *)
Lemma mux_92685 l choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92703 ->
 TE.vtyp (8279%num) te = Fuint 3 ->
 TE.vtyp (8262%num) te = Fuint 64 ->
 TE.vtyp (9632%num) te = Fuint 64 ->
 Store.acc (8279%num) store = from_nat 3 (code l) ->
 Store.acc (9631%num) store = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
 (Store.acc (if code l == 1 then (8262%num) else (9632%num)) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 destruct l.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9632%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8262%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9632%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9632%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9632%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.
Lemma mux_92686 l choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92704 ->
 TE.vtyp (8279%num) te = Fuint 3 ->
 TE.vtyp (8261%num) te = Fuint 64 ->
 TE.vtyp (9631%num) te = Fuint 64 ->
 Store.acc (8279%num) store = from_nat 3 (code l) ->
 Store.acc (9630%num) store = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
 (Store.acc (if code l == 2 then (8261%num) else (9631%num)) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 destruct l.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9631%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9631%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8261%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9631%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9631%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.
Lemma mux_92687 l choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92705 ->
 TE.vtyp (8279%num) te = Fuint 3 ->
 TE.vtyp (8260%num) te = Fuint 64 ->
 TE.vtyp (9630%num) te = Fuint 64 ->
 Store.acc (8279%num) store = from_nat 3 (code l) ->
 Store.acc (9629%num) store = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
 (Store.acc (if code l == 3 then (8260%num) else (9630%num)) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 destruct l.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9630%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9630%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9630%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8260%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9630%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.
Lemma mux_92688 l choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92706 ->
 TE.vtyp (8279%num) te = Fuint 3 ->
 TE.vtyp (8259%num) te = Fuint 64 ->
 TE.vtyp (9629%num) te = Fuint 64 ->
 Store.acc (8279%num) store = from_nat 3 (code l) ->
 Store.acc (9614%num) store = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
 (Store.acc (if code l == 4 then (8259%num) else (9629%num)) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 destruct l.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9629%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9629%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9629%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9629%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [code] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (8259%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.
Lemma selected_lane l choices phase path te store :
 TE.vtyp (8279%num) te = Fuint 3 ->
 TE.vtyp (8263%num) te = Fuint 64 ->
 TE.vtyp (8262%num) te = Fuint 64 ->
 TE.vtyp (8261%num) te = Fuint 64 ->
 TE.vtyp (8260%num) te = Fuint 64 ->
 TE.vtyp (8259%num) te = Fuint 64 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92702 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92703 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92704 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92705 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92706 ->
 Store.acc (8279%num) store = from_nat 3 (code l) ->
 TE.vtyp (9614%num) te = Fuint 64 /\
 Store.acc (9614%num) store = firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (observed_port l) store).
Proof.
 move=> SelectorType L0 L1 L2 L3 L4 E0 E1 E2 E3 E4 Selected.
 have T0 := proj1 E0. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T0. rewrite L0 in T0.
 have T1 := proj1 E1. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T1. rewrite L1 T0 in T1.
 have T2 := proj1 E2. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T2. rewrite L2 T1 in T2.
 have T3 := proj1 E3. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T3. rewrite L3 T2 in T3.
 have T4 := proj1 E4. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T4. rewrite L4 T3 in T4.
 split; first exact T4.
 have V1 := mux_92685 l choices phase path te store E1 SelectorType L1 T0 Selected.
 have V2 := mux_92686 l choices phase path te store E2 SelectorType L2 T1 Selected.
 have V3 := mux_92687 l choices phase path te store E3 SelectorType L3 T2 Selected.
 have V4 := mux_92688 l choices phase path te store E4 SelectorType L4 T3 Selected.
 destruct l.
 - exact (wbu_alu_selected_lane choices phase path te store
     SelectorType L0 L1 L2 L3 L4 E0 E1 E2 E3 E4 Selected).
 - cbn [code] in V1,V2,V3,V4. cbn [observed_port].
   rewrite V4 V3 V2 V1 !(P.fit_idempotent 64). reflexivity.
 - cbn [code] in V2,V3,V4. cbn [observed_port].
   rewrite V4 V3 V2 !(P.fit_idempotent 64). reflexivity.
 - cbn [code] in V3,V4. cbn [observed_port].
   rewrite V4 V3 !(P.fit_idempotent 64). reflexivity.
 - cbn [code] in V4. cbn [observed_port]. exact V4.
Qed.
Definition nodes := [::lo_module_0_stmt_92702;lo_module_0_stmt_92703;lo_module_0_stmt_92704;
 lo_module_0_stmt_92705;lo_module_0_stmt_92706;lo_module_0_stmt_92730].
Lemma checked_nodes : all (check_node dictionary) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma checked_fields :
 check_wire S.table S.base 8279%num 3 /\
 check_wire S.table S.base 8263%num 64 /\
 check_wire S.table S.base 8262%num 64 /\
 check_wire S.table S.base 8261%num 64 /\
 check_wire S.table S.base 8260%num 64 /\
 check_wire S.table S.base 8259%num 64.
Proof. vm_compute. repeat split. Qed.
Lemma checked_in l : chain S.table S.base regs 64 (observed_port l) (reg l) [::94188 + code l].
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma checked_out : chain S.table S.base regs 64 8425%num 9612%num [::94040;93040].
Proof. vm_compute. reflexivity. Qed.
Local Opaque C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem selected_data l :
 Store.acc 8279%num s = from_nat 3 (code l) ->
 Store.acc 8425%num s = C.fit (Fuint 64) (Store.acc (reg l) s).
Proof.
 move=> Selected.
 have [T [A [B [D [E G]]]]] := checked_fields.
 have All := equations snap _ checked_nodes.
 have E0 := List.Forall_inv All. have H1 := List.Forall_inv_tail All.
 have E1 := List.Forall_inv H1. have H2 := List.Forall_inv_tail H1.
 have E2 := List.Forall_inv H2. have H3 := List.Forall_inv_tail H2.
 have E3 := List.Forall_inv H3. have H4 := List.Forall_inv_tail H3.
 have E4 := List.Forall_inv H4. have Alias := List.Forall_inv (List.Forall_inv_tail H4).
 have [Ty V] := selected_lane l choices phase [::] te s
   (wire snap _ _ T) (wire snap _ _ A) (wire snap _ _ B) (wire snap _ _ D)
   (wire snap _ _ E) (wire snap _ _ G) E0 E1 E2 E3 E4 Selected.
 have [_ Vo] := P.node_legacy choices phase [::] te s 9612%num (@Eref VarOrder.T 9614%num) Alias Logic.eq_refl.
 cbn [L.type_of_fexpr] in Vo. rewrite Ty P.value_ref V in Vo.
 rewrite (path_value snap _ _ _ _ checked_out) Vo (path_value snap _ _ _ _ (checked_in l)).
 by rewrite !P.fit_idempotent.
Qed.
End Runtime.
End RFWriteback.
Print Assumptions RFWriteback.selected_data.

Module RFLaneEvent.
Import RFWriteback RFArithmetic RFLocalStep.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary.
Definition lane_spec prev :=
 forall l, Store.acc 8279%num prev = from_nat 3 (code l) ->
 Store.acc 8425%num prev = C.fit (Fuint 64) (Store.acc (reg l) prev).
Lemma recorded choices initial xs states stores :
 logged choices initial xs states stores -> List.Forall lane_spec stores.
Proof.
 move=> Log. induction Log as [|prefix previous prior sample states st Log IH Eval Root].
 - constructor.
 - constructor; last exact IH.
   have [state [te Snap]] := S.evaluated _ _ _ _ _ _ Eval.
   rewrite (S.root Snap) in Root. have Eq := Some_inj Root. subst st.
   exact (selected_data Snap).
Qed.
Definition unit_for op :=
 match op with MulLo | MulHi => MduLane | _ => AluLane end.
Inductive transfer e s prev past : Prop :=
 | still : selected e s = None -> wrote (index e) prev = false ->
   agrees_before e s prev past -> transfer e s prev past
 | issue f x y :
   List.In f families -> selected e s = Some (out f) -> wrote (index e) prev = true ->
   operand (left_alias f) (left f) s = x -> operand (right_alias f) (right f) s = y ->
   Store.acc 8279%num prev = from_nat 3 (code (unit_for (op f))) ->
   low 64 (Store.acc (reg (unit_for (op f))) prev) = low 64 (evaluate (op f) x y) ->
   transfer e s prev past.
Theorem step_from_transfer e s prev past :
 lane_spec prev -> transfer e s prev past -> step e s prev past.
Proof.
 move=> Spec T. destruct T as [None Idle Prior|f x y In Sel Hit X Y Unit Value].
 - exact (retain e s prev past None Idle Prior).
 - apply (execute e s prev past f x y In Sel Hit X Y).
   rewrite (Spec _ Unit) -!P.fit_uint_low P.fit_idempotent. by rewrite !P.fit_uint_low.
Qed.
Local Notation observation := LoFormalCircuit.LoFormalCircuit.observation_phase.
Definition transfers e choices samples result :=
 forall state stores, C.state_at [::] (C.final_state result) = Some state ->
 actual_log choices samples result stores ->
 enabled (target (path e)) choices (observation samples) state ->
 match behead stores with
 | [::] => event e (C.current_values state) [::]
 | prev::past => transfer e (C.current_values state) prev past
 end.
Theorem checked_transfer e choices samples result :
 List.In e lanes -> generated_lo_run choices samples = Some result ->
 transfers e choices samples result ->
 property (target (path e)) choices (observation samples) (C.final_state result).
Proof.
 move=> In Run Steps. apply (generated_event e choices samples result In Run).
 move=> st stores Root Log On. have T := Steps st stores Root Log On.
 destruct Log as [init [_ Log]]. have Fields := recorded _ _ _ _ _ Log.
 destruct stores as [|cur [|prev past]]; try exact T.
 exact (step_from_transfer e _ _ _ (List.Forall_inv (List.Forall_inv_tail Fields)) T).
Qed.
End RFLaneEvent.
Print Assumptions RFLaneEvent.checked_transfer.
