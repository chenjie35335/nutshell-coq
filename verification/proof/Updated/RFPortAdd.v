From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import DUTAdd64Cone DUTAdd64Actual RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortBitwise RFPortLogical.
Module RFAdd.
(* Port the actual ten-way ALU output selection proof. The data types
   are inherited from the same checked graph used for bitwise ALU results. *)
Lemma add64_mux_false_64_65 choices phase path te store sink control left right :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Emux VarOrder.T (@Eref VarOrder.T control) (@Eref VarOrder.T left) (@Eref VarOrder.T right)) ->
 TE.vtyp left te = Fuint 64 -> TE.vtyp right te = Fuint 65 ->
 Store.acc control store = [::false] -> size (Store.acc right store) = 65%nat ->
 Store.acc sink store = Store.acc right store.
Proof.
 move=> Equation LeftType RightType Control Width.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
 unfold DAC.value in Value.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr] in Value.
 rewrite LeftType RightType Control in Value.
 cbn [DAC.L.mylListIn DAC.L.type_of_fexpr] in Value.
 rewrite LeftType RightType in Value.
 cbn in Value.
 rewrite zext0 in Value.
 change (Store.acc sink store = DAC.fit (Fuint 65) (Store.acc right store)) in Value.
 rewrite (dut_fit_at_width _ _ Width) in Value. exact Value.
Qed.
Lemma add64_select_opcode choices phase path te store :
 TE.vtyp (76103%num) te = Fuint 7 ->
 Store.acc (76103%num) store = from_nat 7 64 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17475 ->
 Store.acc (81024%num) store = from_nat 4 0.
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17475] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81024%num) store = DAC.fit (Fuint 4)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 3 0) (TE.vtyp (76103%num) te) (Store.acc (76103%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma add64_select_word choices phase path te store :
 TE.vtyp (76103%num) te = Fuint 7 ->
 Store.acc (76103%num) store = from_nat 7 64 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17502 ->
 Store.acc (81016%num) store = from_nat 1 0.
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17502] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81016%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 5 5) (TE.vtyp (76103%num) te) (Store.acc (76103%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma add64_select_branch choices phase path te store :
 TE.vtyp (76103%num) te = Fuint 7 ->
 Store.acc (76103%num) store = from_nat 7 64 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17513 ->
 Store.acc (80840%num) store = from_nat 1 0.
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17513] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (80840%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 4 4) (TE.vtyp (76103%num) te) (Store.acc (76103%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma add64_compare_1 choices phase path te store :
 TE.vtyp (81024%num) te = Fuint 4 ->
 Store.acc (81024%num) store = from_nat 4 0 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17486 ->
 Store.acc (81043%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17486] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81043%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 1) (TE.vtyp (81024%num) te)
 (from_nat 1 1) (Store.acc (81024%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma add64_compare_2 choices phase path te store :
 TE.vtyp (81024%num) te = Fuint 4 ->
 Store.acc (81024%num) store = from_nat 4 0 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17488 ->
 Store.acc (81041%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17488] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81041%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 2) (TE.vtyp (81024%num) te)
 (from_nat 2 2) (Store.acc (81024%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma add64_compare_3 choices phase path te store :
 TE.vtyp (81024%num) te = Fuint 4 ->
 Store.acc (81024%num) store = from_nat 4 0 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17490 ->
 Store.acc (81038%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17490] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81038%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 2) (TE.vtyp (81024%num) te)
 (from_nat 2 3) (Store.acc (81024%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma add64_compare_4 choices phase path te store :
 TE.vtyp (81024%num) te = Fuint 4 ->
 Store.acc (81024%num) store = from_nat 4 0 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17492 ->
 Store.acc (81035%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17492] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81035%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 3) (TE.vtyp (81024%num) te)
 (from_nat 3 4) (Store.acc (81024%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma add64_compare_5 choices phase path te store :
 TE.vtyp (81024%num) te = Fuint 4 ->
 Store.acc (81024%num) store = from_nat 4 0 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17494 ->
 Store.acc (81033%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17494] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81033%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 3) (TE.vtyp (81024%num) te)
 (from_nat 3 5) (Store.acc (81024%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma add64_compare_6 choices phase path te store :
 TE.vtyp (81024%num) te = Fuint 4 ->
 Store.acc (81024%num) store = from_nat 4 0 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17496 ->
 Store.acc (81030%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17496] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81030%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 3) (TE.vtyp (81024%num) te)
 (from_nat 3 6) (Store.acc (81024%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma add64_compare_7 choices phase path te store :
 TE.vtyp (81024%num) te = Fuint 4 ->
 Store.acc (81024%num) store = from_nat 4 0 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17498 ->
 Store.acc (81027%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17498] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81027%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 3) (TE.vtyp (81024%num) te)
 (from_nat 3 7) (Store.acc (81024%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma add64_compare_13 choices phase path te store :
 TE.vtyp (81024%num) te = Fuint 4 ->
 Store.acc (81024%num) store = from_nat 4 0 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17500 ->
 Store.acc (81023%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17500] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81023%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 4) (TE.vtyp (81024%num) te)
 (from_nat 4 13) (Store.acc (81024%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma add64_actual_mux_chain choices phase path te store :
 size (Store.acc (80994%num) store) = 65%nat ->
 TE.vtyp (81042%num) te = Fuint 64 ->
 TE.vtyp (80994%num) te = Fuint 65 ->
 Store.acc (81043%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17487 ->
 TE.vtyp (81040%num) te = Fuint 64 ->
 TE.vtyp (81039%num) te = Fuint 65 ->
 Store.acc (81041%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17489 ->
 TE.vtyp (81037%num) te = Fuint 64 ->
 TE.vtyp (81036%num) te = Fuint 65 ->
 Store.acc (81038%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17491 ->
 TE.vtyp (81013%num) te = Fuint 64 ->
 TE.vtyp (81034%num) te = Fuint 65 ->
 Store.acc (81035%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17493 ->
 TE.vtyp (81032%num) te = Fuint 64 ->
 TE.vtyp (81031%num) te = Fuint 65 ->
 Store.acc (81033%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17495 ->
 TE.vtyp (81029%num) te = Fuint 64 ->
 TE.vtyp (81028%num) te = Fuint 65 ->
 Store.acc (81030%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17497 ->
 TE.vtyp (81026%num) te = Fuint 64 ->
 TE.vtyp (81025%num) te = Fuint 65 ->
 Store.acc (81027%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17499 ->
 TE.vtyp (81022%num) te = Fuint 64 ->
 TE.vtyp (81021%num) te = Fuint 65 ->
 Store.acc (81023%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17501 ->
 TE.vtyp (81015%num) te = Fuint 64 ->
 TE.vtyp (81014%num) te = Fuint 65 ->
 Store.acc (81016%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17508 ->
 TE.vtyp (80945%num) te = Fuint 64 ->
 TE.vtyp (80944%num) te = Fuint 65 ->
 Store.acc (80840%num) store = [::false] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17586 ->
 Store.acc (80771%num) store = Store.acc (80994%num) store.
Proof.
 move=> Width L0 R0 C0 E0 L1 R1 C1 E1 L2 R2 C2 E2 L3 R3 C3 E3 L4 R4 C4 E4 L5 R5 C5 E5 L6 R6 C6 E6 L7 R7 C7 E7 L8 R8 C8 E8 L9 R9 C9 E9.
 have W0 : size (Store.acc (80994%num) store) = 65%nat.
  exact Width.
 have H0 := add64_mux_false_64_65 choices phase path te store (81039%num) (81043%num) (81042%num) (80994%num) E0 L0 R0 C0 W0.
 have W1 : size (Store.acc (81039%num) store) = 65%nat.
  rewrite H0. exact Width.
 have H1 := add64_mux_false_64_65 choices phase path te store (81036%num) (81041%num) (81040%num) (81039%num) E1 L1 R1 C1 W1.
 have W2 : size (Store.acc (81036%num) store) = 65%nat.
  rewrite H1 H0. exact Width.
 have H2 := add64_mux_false_64_65 choices phase path te store (81034%num) (81038%num) (81037%num) (81036%num) E2 L2 R2 C2 W2.
 have W3 : size (Store.acc (81034%num) store) = 65%nat.
  rewrite H2 H1 H0. exact Width.
 have H3 := add64_mux_false_64_65 choices phase path te store (81031%num) (81035%num) (81013%num) (81034%num) E3 L3 R3 C3 W3.
 have W4 : size (Store.acc (81031%num) store) = 65%nat.
  rewrite H3 H2 H1 H0. exact Width.
 have H4 := add64_mux_false_64_65 choices phase path te store (81028%num) (81033%num) (81032%num) (81031%num) E4 L4 R4 C4 W4.
 have W5 : size (Store.acc (81028%num) store) = 65%nat.
  rewrite H4 H3 H2 H1 H0. exact Width.
 have H5 := add64_mux_false_64_65 choices phase path te store (81025%num) (81030%num) (81029%num) (81028%num) E5 L5 R5 C5 W5.
 have W6 : size (Store.acc (81025%num) store) = 65%nat.
  rewrite H5 H4 H3 H2 H1 H0. exact Width.
 have H6 := add64_mux_false_64_65 choices phase path te store (81021%num) (81027%num) (81026%num) (81025%num) E6 L6 R6 C6 W6.
 have W7 : size (Store.acc (81021%num) store) = 65%nat.
  rewrite H6 H5 H4 H3 H2 H1 H0. exact Width.
 have H7 := add64_mux_false_64_65 choices phase path te store (81014%num) (81023%num) (81022%num) (81021%num) E7 L7 R7 C7 W7.
 have W8 : size (Store.acc (81014%num) store) = 65%nat.
  rewrite H7 H6 H5 H4 H3 H2 H1 H0. exact Width.
 have H8 := add64_mux_false_64_65 choices phase path te store (80944%num) (81016%num) (81015%num) (81014%num) E8 L8 R8 C8 W8.
 have W9 : size (Store.acc (80944%num) store) = 65%nat.
  rewrite H8 H7 H6 H5 H4 H3 H2 H1 H0. exact Width.
 have H9 := add64_mux_false_64_65 choices phase path te store (80771%num) (80840%num) (80945%num) (80944%num) E9 L9 R9 C9 W9.
 rewrite H9 H8 H7 H6 H5 H4 H3 H2 H1 H0. reflexivity.
Qed.

Lemma add64_selected_actual_mux_chain choices phase path te store :
 TE.vtyp (76103%num) te = Fuint 7 ->
 TE.vtyp (81024%num) te = Fuint 4 ->
 Store.acc (76103%num) store = from_nat 7 64 ->
 size (Store.acc (80994%num) store) = 65%nat ->
 TE.vtyp (81042%num) te = Fuint 64 ->
 TE.vtyp (80994%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17487 ->
 TE.vtyp (81040%num) te = Fuint 64 ->
 TE.vtyp (81039%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17489 ->
 TE.vtyp (81037%num) te = Fuint 64 ->
 TE.vtyp (81036%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17491 ->
 TE.vtyp (81013%num) te = Fuint 64 ->
 TE.vtyp (81034%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17493 ->
 TE.vtyp (81032%num) te = Fuint 64 ->
 TE.vtyp (81031%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17495 ->
 TE.vtyp (81029%num) te = Fuint 64 ->
 TE.vtyp (81028%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17497 ->
 TE.vtyp (81026%num) te = Fuint 64 ->
 TE.vtyp (81025%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17499 ->
 TE.vtyp (81022%num) te = Fuint 64 ->
 TE.vtyp (81021%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17501 ->
 TE.vtyp (81015%num) te = Fuint 64 ->
 TE.vtyp (81014%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17508 ->
 TE.vtyp (80945%num) te = Fuint 64 ->
 TE.vtyp (80944%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17586 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17475 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17502 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17513 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17486 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17488 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17490 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17492 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17494 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17496 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17498 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17500 ->
 Store.acc (80771%num) store = Store.acc (80994%num) store.
Proof.
 move=> FuncType OpcodeType Selected Width L0 R0 E0 L1 R1 E1 L2 R2 E2 L3 R3 E3 L4 R4 E4 L5 R5 E5 L6 R6 E6 L7 R7 E7 L8 R8 E8 L9 R9 E9 OpEq WordEq BranchEq Comp0 Comp1 Comp2 Comp3 Comp4 Comp5 Comp6 Comp7.
 have Opcode := add64_select_opcode choices phase path te store FuncType Selected OpEq.
 have C0 := add64_compare_1 choices phase path te store OpcodeType Opcode Comp0.
 have C1 := add64_compare_2 choices phase path te store OpcodeType Opcode Comp1.
 have C2 := add64_compare_3 choices phase path te store OpcodeType Opcode Comp2.
 have C3 := add64_compare_4 choices phase path te store OpcodeType Opcode Comp3.
 have C4 := add64_compare_5 choices phase path te store OpcodeType Opcode Comp4.
 have C5 := add64_compare_6 choices phase path te store OpcodeType Opcode Comp5.
 have C6 := add64_compare_7 choices phase path te store OpcodeType Opcode Comp6.
 have C7 := add64_compare_13 choices phase path te store OpcodeType Opcode Comp7.
 have C8 := add64_select_word choices phase path te store FuncType Selected WordEq.
 have C9 := add64_select_branch choices phase path te store FuncType Selected BranchEq.
 exact (add64_actual_mux_chain choices phase path te store Width L0 R0 C0 E0 L1 R1 C1 E1 L2 R2 C2 E2 L3 R3 C3 E3 L4 R4 C4 E4 L5 R5 C5 E5 L6 R6 C6 E6 L7 R7 C7 E7 L8 R8 C8 E8 L9 R9 C9 E9).
Qed.
Module B := DUTALUBitwise64Bindings.
Module D := DUTALUBitwise64LocalFacts.
Module A := RFArithmetic.
Definition targets64 : seq VarOrder.T := [::81042%num;81040%num;81037%num;81013%num;81032%num;81029%num;81026%num;81022%num;81015%num;80945%num].
Lemma widths64 : check_type_targets targets64 (Fuint 64) (propagate_node_types B.type_nodes (frontier_type_table B.type_frontier)).
Proof. vm_compute. reflexivity. Qed.
Definition targets65 : seq VarOrder.T := [::80994%num;81039%num;81036%num;81034%num;81031%num;81028%num;81025%num;81021%num;81014%num;80944%num].
Lemma widths65 : check_type_targets targets65 (Fuint 65) (propagate_node_types B.type_nodes (frontier_type_table B.type_frontier)).
Proof. vm_compute. reflexivity. Qed.
Definition add64_selection_statements : seq C.stmt := [::lo_module_0_stmt_17487;lo_module_0_stmt_17489;lo_module_0_stmt_17491;lo_module_0_stmt_17493;lo_module_0_stmt_17495;lo_module_0_stmt_17497;lo_module_0_stmt_17499;lo_module_0_stmt_17501;lo_module_0_stmt_17508;lo_module_0_stmt_17586;lo_module_0_stmt_17475;lo_module_0_stmt_17502;lo_module_0_stmt_17513;lo_module_0_stmt_17486;lo_module_0_stmt_17488;lo_module_0_stmt_17490;lo_module_0_stmt_17492;lo_module_0_stmt_17494;lo_module_0_stmt_17496;lo_module_0_stmt_17498;lo_module_0_stmt_17500].
Lemma locations : all (check_node dictionary) add64_selection_statements.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env TE.vtyp S.table S.base dictionary.
Lemma output {choices phase previous sample states}
 (v:ActualFlatEdgeView.edge_view choices phase previous sample states) :
 let s := ActualRegisterLane.lane_store v in
 Store.acc 76103%num s = from_nat 7 64 -> size (Store.acc 80994%num s) = 65 ->
 Store.acc 76381%num s = low 64 (Store.acc 80994%num s).
Proof.
 move=> s Selected AdderSize.
 pose types := ActualFlatEdgeView.view_types v.
 have [Front Equations] := D.type_facts v.
 have FuncType := D.type7 v 76103%num ltac:(by left).
 have OpcodeType := D.type4 v 81024%num ltac:(by left).
 have Ls := checked_type_targets_sound B.type_frontier B.type_nodes targets64 (Fuint 64) types Front Equations widths64.
 have Rs := checked_type_targets_sound B.type_frontier B.type_nodes targets65 (Fuint 65) types Front Equations widths65.
 have Selection : List.Forall (dut_add64_node_equation choices phase [::] types s) add64_selection_statements.
 { apply List.Forall_forall. move=> st M.
   have Ok := N.all_list_member _ _ _ _ locations M. have Node := find_member st Ok.
   destruct st; try discriminate Ok. apply (ActualFlatEdgeView.view_nodes v).
   unfold nut_pending. apply List.filter_In. exact (conj Node Logic.eq_refl). }
 have L0 := Ls 81042%num ltac:(unfold targets64; do 0 right; by left).
 have R0 := Rs 80994%num ltac:(unfold targets65; do 0 right; by left).
 have L1 := Ls 81040%num ltac:(unfold targets64; do 1 right; by left).
 have R1 := Rs 81039%num ltac:(unfold targets65; do 1 right; by left).
 have L2 := Ls 81037%num ltac:(unfold targets64; do 2 right; by left).
 have R2 := Rs 81036%num ltac:(unfold targets65; do 2 right; by left).
 have L3 := Ls 81013%num ltac:(unfold targets64; do 3 right; by left).
 have R3 := Rs 81034%num ltac:(unfold targets65; do 3 right; by left).
 have L4 := Ls 81032%num ltac:(unfold targets64; do 4 right; by left).
 have R4 := Rs 81031%num ltac:(unfold targets65; do 4 right; by left).
 have L5 := Ls 81029%num ltac:(unfold targets64; do 5 right; by left).
 have R5 := Rs 81028%num ltac:(unfold targets65; do 5 right; by left).
 have L6 := Ls 81026%num ltac:(unfold targets64; do 6 right; by left).
 have R6 := Rs 81025%num ltac:(unfold targets65; do 6 right; by left).
 have L7 := Ls 81022%num ltac:(unfold targets64; do 7 right; by left).
 have R7 := Rs 81021%num ltac:(unfold targets65; do 7 right; by left).
 have L8 := Ls 81015%num ltac:(unfold targets64; do 8 right; by left).
 have R8 := Rs 81014%num ltac:(unfold targets65; do 8 right; by left).
 have L9 := Ls 80945%num ltac:(unfold targets64; do 9 right; by left).
 have R9 := Rs 80944%num ltac:(unfold targets65; do 9 right; by left).
 have E17040 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17487.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17042 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17489.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17044 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17491.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17046 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17493.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17048 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17495.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17050 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17497.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17052 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17499.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17054 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17501.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17061 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17508.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17139 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17586.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17028 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17475.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17055 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17502.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17066 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17513.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17039 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17486.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17041 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17488.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17043 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17490.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17045 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17492.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17047 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17494.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17049 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17496.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17051 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17498.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17053 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17500.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have Mux := add64_selected_actual_mux_chain choices phase [::] types s FuncType OpcodeType Selected AdderSize
 L0 R0 E17040 L1 R1 E17042 L2 R2 E17044 L3 R3 E17046 L4 R4 E17048 L5 R5 E17050 L6 R6 E17052 L7 R7 E17054 L8 R8 E17061 L9 R9 E17139
 E17028 E17055 E17066 E17039 E17041 E17043 E17045 E17047 E17049 E17051 E17053.
 rewrite (DUTALUBitwise64LocalOutput.output_low v). exact (f_equal (low 64) Mux).
Qed.
Lemma evaluate_add x y :
 A.evaluate A.AddOp x y = low 64 (L.addB_ext x y).
Proof.
 change (C.fit (Fuint 64) (low (size (C.fit (Fuint 65) (L.addB_ext x y)) - 1)
  (C.fit (Fuint 65) (L.addB_ext x y))) = low 64 (L.addB_ext x y)).
 rewrite !P.fit_uint_low size_low. change (low 64 (low 64 (low 65 (L.addB_ext x y))) = low 64 (L.addB_ext x y)).
 by rewrite !low_low.
Qed.
Definition add_result s :=
 Store.acc 76103%num s = from_nat 7 64 ->
 Store.acc 8860%num s = A.evaluate A.AddOp (Store.acc 76105%num s) (Store.acc 76104%num s).
Theorem add_execution choices phase previous sample states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] 0%num [::]
    previous sample false = Some states ->
 forall st, C.state_at [::] states = Some st -> add_result (C.current_values st).
Proof.
 move=> Run st St.
 have [state [types [Root [Equations [Types [LeftSize RightSize]]]]]] :=
   add64_typed_evaluation choices phase previous sample false states Run.
 have [v _] := ActualFlatEdgeView.successful_edge_view choices phase previous sample states Run.
 have [r [te Snap]] := S.evaluated choices phase previous sample false states Run.
 rewrite St in Root. have Eq := Some_inj Root. subst state.
 have H := ActualFlatEdgeView.view_root v. rewrite St in H. have Eq := Some_inj H. subst st.
 rewrite (S.root Snap) in St. have Eq := Some_inj St. subst r.
 move=> Selected.
 have FuncType : TE.vtyp 76103%num types = Fuint 7.
 { apply Types. cbn [add64_runtime_wires List.In]. tauto. }
 have LeftType : TE.vtyp 76105%num types = Fuint 64.
 { apply Types. cbn [add64_runtime_wires List.In]. tauto. }
 have RightType : TE.vtyp 76104%num types = Fuint 64.
 { apply Types. cbn [add64_runtime_wires List.In]. tauto. }
 have [_ [Adder _]] := dut_add64_adder_contract choices phase [::] types
   (C.current_values (ActualFlatEdgeView.view_state v)) _ _ Equations FuncType LeftType RightType
   Selected Logic.eq_refl Logic.eq_refl LeftSize RightSize.
 have AdderSize : size (Store.acc 80994%num (ActualRegisterLane.lane_store v)) = 65.
 { by rewrite /ActualRegisterLane.lane_store Adder L.size_addB_ext LeftSize RightSize. }
 have V := output v Selected AdderSize. unfold ActualRegisterLane.lane_store in V.
 rewrite (path_value Snap _ _ _ _ RFLogical.route) V Adder evaluate_add.
 exact (P.fit_at_width _ _ (size_low _ _)).
Qed.
End RFAdd.
Print Assumptions RFAdd.add_execution.
