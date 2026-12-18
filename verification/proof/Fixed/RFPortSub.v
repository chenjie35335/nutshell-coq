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
From NutFixed Require Import DUTAdd64Cone DUTAdd64Actual RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortBitwise RFPortLogical.
From NutFixed Require Import RFPortAdd.
Module RFSub.
Import RFAdd.
Definition dut_sub64_result65 left right:=low 65(firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext(firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left(invB right))[::true]).
Definition dut_sub64_extended_path left right :=
 DAC.fit(Fuint 65)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op(Utail 1)(Fuint 66)
 (DAC.fit(Fuint 66)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext(DAC.fit(Fuint 65)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left(invB right)))[::true]))).
Lemma dut_sub64_extended_path_correct left right:
 size left=64%nat ->size right=64%nat ->dut_sub64_extended_path left right=dut_sub64_result65 left right.
Proof.
 move=>Left Right.
 have Inverted:size(invB right)=64%nat by rewrite size_invB Right.
 have SumSize:size(firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left(invB right))=65%nat by rewrite firrtl.Firrtl_with_implicit_widths.LoFirrtl.size_addB_ext Left Inverted.
 have WideSize:size(firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext(firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left(invB right))[::true])=66%nat by rewrite firrtl.Firrtl_with_implicit_widths.LoFirrtl.size_addB_ext SumSize.
 rewrite /dut_sub64_extended_path(dut_fit_at_width _ _ SumSize)(dut_fit_at_width _ _ WideSize).
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op]. rewrite WideSize.
 change(DAC.fit(Fuint 65)(low 65(firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext(firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left(invB right))[::true]))=dut_sub64_result65 left right).
 rewrite dut_fit_uint_low(low_low _ (leqnn 65)). reflexivity.
Qed.
Lemma dut_sub64_modular_value left right:
 size right=64%nat ->to_Zpos(low 64(dut_sub64_result65 left right))=((to_Zpos left-to_Zpos right)mod 2^64)%Z.
Proof.
 move=>Right. rewrite /dut_sub64_result65(low_low _ (Logic.eq_refl true:64<=65)).
 rewrite -to_Zpos_mod_pow2 !firrtl.Firrtl_with_implicit_widths.LoFirrtl.to_Zpos_addB_ext to_Zpos_invB.
 change(((to_Zpos left+to_Zneg right)+1)mod 2^64=(to_Zpos left-to_Zpos right)mod 2^64)%Z.
 have Complement:=to_Zpos_add_to_Zneg right. rewrite Right in Complement.
 have Equal:((to_Zpos left+to_Zneg right)+1=(to_Zpos left-to_Zpos right)+1*(2^64))%Z by lia.
 rewrite Equal Z.mod_add;[reflexivity|discriminate].
Qed.
Theorem dut_sub64_adder_contract choices phase path te s left right :
  dut_add64_driver_equations choices phase path te s ->
  TE.vtyp (76115%num) te = Fuint 7 ->
  TE.vtyp (76117%num) te = Fuint 64 ->
  TE.vtyp (76116%num) te = Fuint 64 ->
  Store.acc (76115%num) s = from_nat 7 8 ->
  Store.acc (76117%num) s = left -> Store.acc (76116%num) s = right ->
  size left = 64%nat -> size right = 64%nat ->
  Store.acc (81078%num) s = [::true] /\
  Store.acc (81006%num) s = dut_sub64_result65 left right /\
  to_Zpos (low 64 (Store.acc (81006%num) s)) =
    ((to_Zpos left - to_Zpos right) mod 2 ^ 64)%Z.
Proof.
  move=> Equations FuncType LeftType RightType Selected LeftValue RightValue LeftSize RightSize.
  inversion Equations as [|head0 rest0 H0 Tail0]; subst head0 rest0.
  inversion Tail0 as [|head1 rest1 H1 Tail1]; subst head1 rest1.
  inversion Tail1 as [|head2 rest2 H2 Tail2]; subst head2 rest2.
  inversion Tail2 as [|head3 rest3 H3 Tail3]; subst head3 rest3.
  inversion Tail3 as [|head4 rest4 H4 Tail4]; subst head4 rest4.
  inversion Tail4 as [|head5 rest5 H5 Tail5]; subst head5 rest5.
  inversion Tail5 as [|head6 rest6 H6 Tail6]; subst head6 rest6.
  inversion Tail6 as [|head7 rest7 H7 Tail7]; subst head7 rest7.
  cbn [dut_add64_node_equation lo_module_0_stmt_17452] in H0.
  cbn [dut_add64_node_equation lo_module_0_stmt_17453] in H1.
  cbn [dut_add64_node_equation lo_module_0_stmt_17454] in H2.
  cbn [dut_add64_node_equation lo_module_0_stmt_17455] in H3.
  cbn [dut_add64_node_equation lo_module_0_stmt_17456] in H4.
  cbn [dut_add64_node_equation lo_module_0_stmt_17457] in H5.
  cbn [dut_add64_node_equation lo_module_0_stmt_17458] in H6.
  cbn [dut_add64_node_equation lo_module_0_stmt_17459] in H7.
  have [T0 V0] := dut_add64_node_legacy_value choices phase path te s _ _ H0 (Logic.eq_refl true).
  have [T1 V1] := dut_add64_node_legacy_value choices phase path te s _ _ H1 (Logic.eq_refl true).
  have [T2 V2] := dut_add64_node_legacy_value choices phase path te s _ _ H2 (Logic.eq_refl true).
  have [T3 V3] := dut_add64_node_legacy_value choices phase path te s _ _ H3 (Logic.eq_refl true).
  have [T4 V4] := dut_add64_node_legacy_value choices phase path te s _ _ H4 (Logic.eq_refl true).
  have [T5 V5] := dut_add64_node_legacy_value choices phase path te s _ _ H5 (Logic.eq_refl true).
  have [T6 V6] := dut_add64_node_legacy_value choices phase path te s _ _ H6 (Logic.eq_refl true).
  have [T7 V7] := dut_add64_node_legacy_value choices phase path te s _ _ H7 (Logic.eq_refl true).
  change (TE.vtyp (81083%num) te = Fuint 1) in T0.
  change (Store.acc (81083%num) s = DAC.fit (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 6 6) (TE.vtyp (76115%num) te) (Store.acc (76115%num) s))) in V0.
  rewrite FuncType Selected in V0.
  change (Store.acc (81083%num) s = [::false]) in V0.
  change (TE.vtyp (81078%num) te = Fuint 1) in T1.
  change (Store.acc (81078%num) s = DAC.fit (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (TE.vtyp (81083%num) te) (Fuint 1)
      (Store.acc (81083%num) s) [::false])) in V1.
  rewrite T0 V0 in V1.
  change (Store.acc (81078%num) s = [::true]) in V1.
  change (TE.vtyp (81082%num) te = Fuint 1) in T2.
  change (Store.acc (81082%num) s = DAC.fit (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 0 0) (TE.vtyp (81078%num) te) (Store.acc (81078%num) s))) in V2.
  rewrite T1 V1 in V2.
  change (Store.acc (81082%num) s = [::true]) in V2.
  change (TE.vtyp (81081%num) te = Fuint 64) in T3.
  change (Store.acc (81081%num) s = DAC.fit (Fuint 64)
    (if ~~ is_zero (Store.acc (81082%num) s) then ones 64 else zeros 64)) in V3.
  rewrite V2 in V3.
  change (Store.acc (81081%num) s = ones 64) in V3.
  change (TE.vtyp (81080%num) te = firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr
    (@Eprim_binop VarOrder.T Bxor (@Eref VarOrder.T (76116%num))
      (@Eref VarOrder.T (81081%num))) te) in T4.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T4. rewrite RightType T3 in T4.
  change (TE.vtyp (81080%num) te = Fuint 64) in T4.
  change (Store.acc (81080%num) s = DAC.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Bxor
      (@Eref VarOrder.T (76116%num)) (@Eref VarOrder.T (81081%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bxor (TE.vtyp (76116%num) te) (TE.vtyp (81081%num) te)
      (Store.acc (76116%num) s) (Store.acc (81081%num) s))) in V4.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V4. rewrite RightType T3 RightValue V3 in V4.
  change (Store.acc (81080%num) s = DAC.fit (Fuint 64)
    (xorB (zext 0 right) (zext 0 (ones 64)))) in V4.
  rewrite !zext0 in V4.
  have XorOne : xorB right (ones 64) = invB right.
  { by rewrite -RightSize xorBC xor1B. }
  have InvertedSize:size(invB right)=64%nat by rewrite size_invB RightSize.
  rewrite XorOne (dut_fit_at_width _ _ InvertedSize) in V4.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T5. rewrite LeftType T4 in T5.
  change (TE.vtyp (81079%num) te = Fuint 65) in T5.
  change (Store.acc (81079%num) s = DAC.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Badd
      (@Eref VarOrder.T (76117%num)) (@Eref VarOrder.T (81080%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Badd (TE.vtyp (76117%num) te) (TE.vtyp (81080%num) te)
      (Store.acc (76117%num) s) (Store.acc (81080%num) s))) in V5.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V5. rewrite LeftType T4 LeftValue V4 in V5.
  change (Store.acc (81079%num) s = DAC.fit (Fuint 65) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left (invB right))) in V5.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T6. rewrite T5 T1 in T6.
  change (TE.vtyp (81077%num) te = Fuint 66) in T6.
  change (Store.acc (81077%num) s = DAC.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Badd
      (@Eref VarOrder.T (81079%num)) (@Eref VarOrder.T (81078%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Badd (TE.vtyp (81079%num) te) (TE.vtyp (81078%num) te)
      (Store.acc (81079%num) s) (Store.acc (81078%num) s))) in V6.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V6. rewrite T5 T1 V5 V1 in V6.
  change (Store.acc (81077%num) s = DAC.fit (Fuint 66)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext (DAC.fit (Fuint 65) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left (invB right))) [::true])) in V6.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T7. rewrite T6 in T7.
  change (TE.vtyp (81006%num) te = Fuint 65) in T7.
  change (Store.acc (81006%num) s = DAC.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (81077%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Utail 1) (TE.vtyp (81077%num) te) (Store.acc (81077%num) s))) in V7.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V7. rewrite T6 V6 in V7.
  change (Store.acc (81006%num) s = dut_sub64_extended_path left right) in V7.
  rewrite (dut_sub64_extended_path_correct _ _ LeftSize RightSize) in V7.
  split; [exact V1|]. split; [exact V7|].
  rewrite V7. exact (dut_sub64_modular_value left right RightSize).
Qed.

Lemma sub64_select_opcode choices phase path te store :
 TE.vtyp (76115%num) te = Fuint 7 ->
 Store.acc (76115%num) store = from_nat 7 8 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17481 ->
 Store.acc (81036%num) store = from_nat 4 8.
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17481] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81036%num) store = DAC.fit (Fuint 4)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 3 0) (TE.vtyp (76115%num) te) (Store.acc (76115%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma sub64_select_word choices phase path te store :
 TE.vtyp (76115%num) te = Fuint 7 ->
 Store.acc (76115%num) store = from_nat 7 8 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17508 ->
 Store.acc (81028%num) store = from_nat 1 0.
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17508] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81028%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 5 5) (TE.vtyp (76115%num) te) (Store.acc (76115%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma sub64_select_branch choices phase path te store :
 TE.vtyp (76115%num) te = Fuint 7 ->
 Store.acc (76115%num) store = from_nat 7 8 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17519 ->
 Store.acc (80852%num) store = from_nat 1 0.
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17519] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (80852%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 4 4) (TE.vtyp (76115%num) te) (Store.acc (76115%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma sub64_compare_1 choices phase path te store :
 TE.vtyp (81036%num) te = Fuint 4 ->
 Store.acc (81036%num) store = from_nat 4 8 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17492 ->
 Store.acc (81055%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17492] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81055%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 1) (TE.vtyp (81036%num) te)
 (from_nat 1 1) (Store.acc (81036%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma sub64_compare_2 choices phase path te store :
 TE.vtyp (81036%num) te = Fuint 4 ->
 Store.acc (81036%num) store = from_nat 4 8 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17494 ->
 Store.acc (81053%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17494] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81053%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 2) (TE.vtyp (81036%num) te)
 (from_nat 2 2) (Store.acc (81036%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma sub64_compare_3 choices phase path te store :
 TE.vtyp (81036%num) te = Fuint 4 ->
 Store.acc (81036%num) store = from_nat 4 8 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17496 ->
 Store.acc (81050%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17496] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81050%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 2) (TE.vtyp (81036%num) te)
 (from_nat 2 3) (Store.acc (81036%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma sub64_compare_4 choices phase path te store :
 TE.vtyp (81036%num) te = Fuint 4 ->
 Store.acc (81036%num) store = from_nat 4 8 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17498 ->
 Store.acc (81047%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17498] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81047%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 3) (TE.vtyp (81036%num) te)
 (from_nat 3 4) (Store.acc (81036%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma sub64_compare_5 choices phase path te store :
 TE.vtyp (81036%num) te = Fuint 4 ->
 Store.acc (81036%num) store = from_nat 4 8 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17500 ->
 Store.acc (81045%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17500] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81045%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 3) (TE.vtyp (81036%num) te)
 (from_nat 3 5) (Store.acc (81036%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma sub64_compare_6 choices phase path te store :
 TE.vtyp (81036%num) te = Fuint 4 ->
 Store.acc (81036%num) store = from_nat 4 8 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17502 ->
 Store.acc (81042%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17502] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81042%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 3) (TE.vtyp (81036%num) te)
 (from_nat 3 6) (Store.acc (81036%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma sub64_compare_7 choices phase path te store :
 TE.vtyp (81036%num) te = Fuint 4 ->
 Store.acc (81036%num) store = from_nat 4 8 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17504 ->
 Store.acc (81039%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17504] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81039%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 3) (TE.vtyp (81036%num) te)
 (from_nat 3 7) (Store.acc (81036%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma sub64_compare_13 choices phase path te store :
 TE.vtyp (81036%num) te = Fuint 4 ->
 Store.acc (81036%num) store = from_nat 4 8 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17506 ->
 Store.acc (81035%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17506] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (81035%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 4) (TE.vtyp (81036%num) te)
 (from_nat 4 13) (Store.acc (81036%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Lemma sub64_selected_actual_mux_chain choices phase path te store :
 TE.vtyp (76115%num) te = Fuint 7 ->
 TE.vtyp (81036%num) te = Fuint 4 ->
 Store.acc (76115%num) store = from_nat 7 8 ->
 size (Store.acc (81006%num) store) = 65%nat ->
 TE.vtyp (81054%num) te = Fuint 64 ->
 TE.vtyp (81006%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17493 ->
 TE.vtyp (81052%num) te = Fuint 64 ->
 TE.vtyp (81051%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17495 ->
 TE.vtyp (81049%num) te = Fuint 64 ->
 TE.vtyp (81048%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17497 ->
 TE.vtyp (81025%num) te = Fuint 64 ->
 TE.vtyp (81046%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17499 ->
 TE.vtyp (81044%num) te = Fuint 64 ->
 TE.vtyp (81043%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17501 ->
 TE.vtyp (81041%num) te = Fuint 64 ->
 TE.vtyp (81040%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17503 ->
 TE.vtyp (81038%num) te = Fuint 64 ->
 TE.vtyp (81037%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17505 ->
 TE.vtyp (81034%num) te = Fuint 64 ->
 TE.vtyp (81033%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17507 ->
 TE.vtyp (81027%num) te = Fuint 64 ->
 TE.vtyp (81026%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17514 ->
 TE.vtyp (80957%num) te = Fuint 64 ->
 TE.vtyp (80956%num) te = Fuint 65 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17592 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17481 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17508 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17519 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17492 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17494 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17496 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17498 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17500 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17502 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17504 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17506 ->
 Store.acc (80783%num) store = Store.acc (81006%num) store.
Proof.
 move=> FuncType OpcodeType Selected Width L0 R0 E0 L1 R1 E1 L2 R2 E2 L3 R3 E3 L4 R4 E4 L5 R5 E5 L6 R6 E6 L7 R7 E7 L8 R8 E8 L9 R9 E9 OpEq WordEq BranchEq Comp0 Comp1 Comp2 Comp3 Comp4 Comp5 Comp6 Comp7.
 have Opcode := sub64_select_opcode choices phase path te store FuncType Selected OpEq.
 have C0 := sub64_compare_1 choices phase path te store OpcodeType Opcode Comp0.
 have C1 := sub64_compare_2 choices phase path te store OpcodeType Opcode Comp1.
 have C2 := sub64_compare_3 choices phase path te store OpcodeType Opcode Comp2.
 have C3 := sub64_compare_4 choices phase path te store OpcodeType Opcode Comp3.
 have C4 := sub64_compare_5 choices phase path te store OpcodeType Opcode Comp4.
 have C5 := sub64_compare_6 choices phase path te store OpcodeType Opcode Comp5.
 have C6 := sub64_compare_7 choices phase path te store OpcodeType Opcode Comp6.
 have C7 := sub64_compare_13 choices phase path te store OpcodeType Opcode Comp7.
 have C8 := sub64_select_word choices phase path te store FuncType Selected WordEq.
 have C9 := sub64_select_branch choices phase path te store FuncType Selected BranchEq.
 exact (add64_actual_mux_chain choices phase path te store Width L0 R0 C0 E0 L1 R1 C1 E1 L2 R2 C2 E2 L3 R3 C3 E3 L4 R4 C4 E4 L5 R5 C5 E5 L6 R6 C6 E6 L7 R7 C7 E7 L8 R8 C8 E8 L9 R9 C9 E9).
Qed.
Lemma reference_sub64_low left right:
 size left=64%nat ->size right=64%nat ->low 64(firrtl.Firrtl_with_implicit_widths.LoFirrtl.subB_ext left right)=subB left right.
Proof.
 move=>Left Right. rewrite /firrtl.Firrtl_with_implicit_widths.LoFirrtl.subB_ext Left Right maxnn.
 change(low 64(subB(zext 1 left)(zext 1 right))=subB left right).
 have BL:64<=size(zext 1 left)by rewrite size_zext Left.
 have BR:64<=size(zext 1 right)by rewrite size_zext Right.
 rewrite(low_subB BL BR).
 have KL:low 64(zext 1 left)=left by rewrite -{1}Left low_zext.
 have KR:low 64(zext 1 right)=right by rewrite -{1}Right low_zext.
 by rewrite KL KR.
Qed.
Lemma reference_sub64_modular_value left right:
 size left=64%nat ->size right=64%nat ->
 to_Zpos(low 64(firrtl.Firrtl_with_implicit_widths.LoFirrtl.subB_ext left right))=((to_Zpos left-to_Zpos right)mod 2^64)%Z.
Proof.
 move=>Left Right. have Equal:size left=size right by rewrite Left Right.
 rewrite(reference_sub64_low _ _ Left Right)(to_Zpos_subB' Equal)Left. reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env TE.vtyp S.table S.base dictionary.
Lemma output {choices phase previous sample states}
 (v:ActualFlatEdgeView.edge_view choices phase previous sample states) :
 let s := ActualRegisterLane.lane_store v in
 Store.acc 76115%num s = from_nat 7 8 -> size (Store.acc 81006%num s) = 65 ->
 Store.acc 76393%num s = low 64 (Store.acc 81006%num s).
Proof.
 move=> s Selected AdderSize.
 pose types := ActualFlatEdgeView.view_types v.
 have [Front Equations] := D.type_facts v.
 have FuncType := D.type7 v 76115%num ltac:(by left).
 have OpcodeType := D.type4 v 81036%num ltac:(by left).
 have Ls := checked_type_targets_sound B.type_frontier B.type_nodes targets64 (Fuint 64) types Front Equations widths64.
 have Rs := checked_type_targets_sound B.type_frontier B.type_nodes targets65 (Fuint 65) types Front Equations widths65.
 have Selection : List.Forall (dut_add64_node_equation choices phase [::] types s) add64_selection_statements.
 { apply List.Forall_forall. move=> st M.
   have Ok := N.all_list_member _ _ _ _ locations M. have Node := find_member st Ok.
   destruct st; try discriminate Ok. apply (ActualFlatEdgeView.view_nodes v).
   unfold nut_pending. apply List.filter_In. exact (conj Node Logic.eq_refl). }
 have L0 := Ls 81054%num ltac:(unfold targets64; do 0 right; by left).
 have R0 := Rs 81006%num ltac:(unfold targets65; do 0 right; by left).
 have L1 := Ls 81052%num ltac:(unfold targets64; do 1 right; by left).
 have R1 := Rs 81051%num ltac:(unfold targets65; do 1 right; by left).
 have L2 := Ls 81049%num ltac:(unfold targets64; do 2 right; by left).
 have R2 := Rs 81048%num ltac:(unfold targets65; do 2 right; by left).
 have L3 := Ls 81025%num ltac:(unfold targets64; do 3 right; by left).
 have R3 := Rs 81046%num ltac:(unfold targets65; do 3 right; by left).
 have L4 := Ls 81044%num ltac:(unfold targets64; do 4 right; by left).
 have R4 := Rs 81043%num ltac:(unfold targets65; do 4 right; by left).
 have L5 := Ls 81041%num ltac:(unfold targets64; do 5 right; by left).
 have R5 := Rs 81040%num ltac:(unfold targets65; do 5 right; by left).
 have L6 := Ls 81038%num ltac:(unfold targets64; do 6 right; by left).
 have R6 := Rs 81037%num ltac:(unfold targets65; do 6 right; by left).
 have L7 := Ls 81034%num ltac:(unfold targets64; do 7 right; by left).
 have R7 := Rs 81033%num ltac:(unfold targets65; do 7 right; by left).
 have L8 := Ls 81027%num ltac:(unfold targets64; do 8 right; by left).
 have R8 := Rs 81026%num ltac:(unfold targets65; do 8 right; by left).
 have L9 := Ls 80957%num ltac:(unfold targets64; do 9 right; by left).
 have R9 := Rs 80956%num ltac:(unfold targets65; do 9 right; by left).
 have E17040 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17493.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17042 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17495.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17044 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17497.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17046 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17499.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17048 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17501.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17050 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17503.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17052 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17505.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17054 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17507.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17061 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17514.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17139 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17592.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17028 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17481.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17055 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17508.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17066 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17519.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17039 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17492.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17041 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17494.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17043 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17496.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17045 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17498.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17047 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17500.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17049 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17502.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17051 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17504.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have E17053 : dut_add64_node_equation choices phase [::] types s lo_module_0_stmt_17506.
 { apply (proj1 (List.Forall_forall _ _) Selection).
   unfold add64_selection_statements; repeat (first [left; reflexivity | right]). }
 have Mux := sub64_selected_actual_mux_chain choices phase [::] types s FuncType OpcodeType Selected AdderSize
 L0 R0 E17040 L1 R1 E17042 L2 R2 E17044 L3 R3 E17046 L4 R4 E17048 L5 R5 E17050 L6 R6 E17052 L7 R7 E17054 L8 R8 E17061 L9 R9 E17139
 E17028 E17055 E17066 E17039 E17041 E17043 E17045 E17047 E17049 E17051 E17053.
 rewrite (DUTALUBitwise64LocalOutput.output_low v). exact (f_equal (low 64) Mux).
Qed.
Lemma evaluate_sub x y :
 A.evaluate A.SubOp x y = low 64 (L.subB_ext x y).
Proof.
 change (C.fit (Fuint 64) (low (size (C.fit (Fuint 65) (L.subB_ext x y)) - 1)
  (C.fit (Fuint 65) (L.subB_ext x y))) = low 64 (L.subB_ext x y)).
 rewrite !P.fit_uint_low size_low. change (low 64 (low 64 (low 65 (L.subB_ext x y))) = low 64 (L.subB_ext x y)).
 by rewrite !low_low.
Qed.
Definition sub_result s :=
 Store.acc 76115%num s = from_nat 7 8 ->
 Store.acc 8860%num s = A.evaluate A.SubOp (Store.acc 76117%num s) (Store.acc 76116%num s).
Theorem sub_execution choices phase previous sample states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] 0%num [::]
    previous sample false = Some states ->
 forall st, C.state_at [::] states = Some st -> sub_result (C.current_values st).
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
 have FuncType : TE.vtyp 76115%num types = Fuint 7.
 { apply Types. cbn [add64_runtime_wires List.In]. tauto. }
 have LeftType : TE.vtyp 76117%num types = Fuint 64.
 { apply Types. cbn [add64_runtime_wires List.In]. tauto. }
 have RightType : TE.vtyp 76116%num types = Fuint 64.
 { apply Types. cbn [add64_runtime_wires List.In]. tauto. }
 have [_ [Adder Sum]] := dut_sub64_adder_contract choices phase [::] types
   (C.current_values (ActualFlatEdgeView.view_state v)) _ _ Equations FuncType LeftType RightType
   Selected Logic.eq_refl Logic.eq_refl LeftSize RightSize.
 have AdderSize : size (Store.acc 81006%num (ActualRegisterLane.lane_store v)) = 65.
 { by rewrite /ActualRegisterLane.lane_store Adder /dut_sub64_result65 size_low. }
 have V := output v Selected AdderSize. unfold ActualRegisterLane.lane_store in V.
 rewrite (path_value Snap _ _ _ _ RFLogical.route) V evaluate_sub (P.fit_at_width _ _ (size_low _ _)).
 apply to_Zpos_inj_ss; first by rewrite !size_low.
 rewrite (reference_sub64_modular_value _ _ LeftSize RightSize). exact Sum.
Qed.
End RFSub.
Print Assumptions RFSub.sub_execution.
