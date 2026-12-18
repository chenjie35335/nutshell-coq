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
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutFixed Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutFixed Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutFixed Require Import RFPortShiftDUT RFPortDivUnsignedWord RFPortAdd RFPortSub RFPortCompare RFPortPaired.
From NutProof Require SLLWArithmeticFacts SRLWArithmeticFacts SRAWArithmeticFacts.
Import RFSub.
From NutFixed Require Import RFPortMulOperands.
From NutFixed Require Import RFPortWordDUT.
Import ActualWordOperands.
Module CSRPortIFUJumpAdder.
(* Generalize DUTADDWAdder.adder_contract to every ADD-class ALU opcode.
   In particular this includes all four JAL/JALR operation tags. *)
Theorem adder_contract choices phase path te s left right :
  dut_add64_driver_equations choices phase path te s ->
  TE.vtyp (76115%num) te = Fuint 7 ->
  TE.vtyp (76117%num) te = Fuint 64 ->
  TE.vtyp (76116%num) te = Fuint 64 ->
  NBitsDef.extract 6 6 (Store.acc (76115%num) s) = [::true] ->
  Store.acc (76117%num) s = left -> Store.acc (76116%num) s = right ->
  size left = 64%nat -> size right = 64%nat ->
  Store.acc (81078%num) s = [::false] /\
  Store.acc (81006%num) s = firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right /\
  to_Zpos (low 64 (Store.acc (81006%num) s)) =
    ((to_Zpos left + to_Zpos right) mod 2 ^ 64)%Z.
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
  rewrite FuncType in V0.
  change (Store.acc (81083%num) s = DAC.fit (Fuint 1)
    (NBitsDef.extract 6 6 (Store.acc (76115%num) s))) in V0.
  rewrite Selected in V0.
  change (Store.acc (81083%num) s = [::true]) in V0.
  change (TE.vtyp (81078%num) te = Fuint 1) in T1.
  change (Store.acc (81078%num) s = DAC.fit (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (TE.vtyp (81083%num) te) (Fuint 1)
      (Store.acc (81083%num) s) [::false])) in V1.
  rewrite T0 V0 in V1.
  change (Store.acc (81078%num) s = [::false]) in V1.
  change (TE.vtyp (81082%num) te = Fuint 1) in T2.
  change (Store.acc (81082%num) s = DAC.fit (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 0 0) (TE.vtyp (81078%num) te) (Store.acc (81078%num) s))) in V2.
  rewrite T1 V1 in V2.
  change (Store.acc (81082%num) s = [::false]) in V2.
  change (TE.vtyp (81081%num) te = Fuint 64) in T3.
  change (Store.acc (81081%num) s = DAC.fit (Fuint 64)
    (if ~~ is_zero (Store.acc (81082%num) s) then ones 64 else zeros 64)) in V3.
  rewrite V2 in V3.
  change (Store.acc (81081%num) s = zeros 64) in V3.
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
    (xorB (zext 0 right) (zext 0 (zeros 64)))) in V4.
  rewrite !zext0 in V4.
  have XorZero : xorB right (zeros 64) = right.
  { by rewrite -RightSize xorBC xor0B. }
  rewrite XorZero (dut_fit_at_width _ _ RightSize) in V4.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T5. rewrite LeftType T4 in T5.
  change (TE.vtyp (81079%num) te = Fuint 65) in T5.
  change (Store.acc (81079%num) s = DAC.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Badd
      (@Eref VarOrder.T (76117%num)) (@Eref VarOrder.T (81080%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Badd (TE.vtyp (76117%num) te) (TE.vtyp (81080%num) te)
      (Store.acc (76117%num) s) (Store.acc (81080%num) s))) in V5.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V5. rewrite LeftType T4 LeftValue V4 in V5.
  change (Store.acc (81079%num) s = DAC.fit (Fuint 65) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right)) in V5.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T6. rewrite T5 T1 in T6.
  change (TE.vtyp (81077%num) te = Fuint 66) in T6.
  change (Store.acc (81077%num) s = DAC.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Badd
      (@Eref VarOrder.T (81079%num)) (@Eref VarOrder.T (81078%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Badd (TE.vtyp (81079%num) te) (TE.vtyp (81078%num) te)
      (Store.acc (81079%num) s) (Store.acc (81078%num) s))) in V6.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V6. rewrite T5 T1 V5 V1 in V6.
  change (Store.acc (81077%num) s = DAC.fit (Fuint 66)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext (DAC.fit (Fuint 65) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right)) [::false])) in V6.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T7. rewrite T6 in T7.
  change (TE.vtyp (81006%num) te = Fuint 65) in T7.
  change (Store.acc (81006%num) s = DAC.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (81077%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Utail 1) (TE.vtyp (81077%num) te) (Store.acc (81077%num) s))) in V7.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V7. rewrite T6 V6 in V7.
  change (Store.acc (81006%num) s = dut_add64_extended_path left right) in V7.
  rewrite (dut_add64_extended_path_correct _ _ LeftSize RightSize) in V7.
  split; [exact V1|]. split; [exact V7|].
  rewrite V7. exact (dut_add64_modular_value left right).
Qed.
Theorem actual_adder {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 NBitsDef.extract 6 6 (Store.acc 76115%num(ActualRegisterLane.lane_store view))=[::true] ->
 Store.acc 81006%num(ActualRegisterLane.lane_store view)=LoFirrtl.addB_ext
 (Store.acc 76117%num(ActualRegisterLane.lane_store view))
 (Store.acc 76116%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Selected.
 have Equations:dut_add64_driver_equations choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view).
 { unfold dut_add64_driver_equations,dut_add64_cone_stmts.
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 0 81083%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 1 81078%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 2 81082%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 3 81081%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 4 81080%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 5 81079%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 6 81077%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 7 81006%num _ Logic.eq_refl Logic.eq_refl).
   constructor. }
 have FT:=DUTALUBitwise64WireTypes.field_type view 76115%num(Fuint 7)ltac:(cbn[DUTALUBitwise64WireTypes.typed_fields List.In];tauto).
 have LT:=DUTALUBitwise64WireTypes.field_type view 76117%num(Fuint 64)ltac:(cbn[DUTALUBitwise64WireTypes.typed_fields List.In];tauto).
 have RT:=DUTALUBitwise64WireTypes.field_type view 76116%num(Fuint 64)ltac:(cbn[DUTALUBitwise64WireTypes.typed_fields List.In];tauto).
 have LW:size(Store.acc 76117%num(ActualRegisterLane.lane_store view))=64 by rewrite(dut_operand_41619_from_register choices phase previous inputs states view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have RW:size(Store.acc 76116%num(ActualRegisterLane.lane_store view))=64 by rewrite(dut_operand_41618_from_register choices phase previous inputs states view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[_[Adder _]]:=adder_contract choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)_ _ Equations FT LT RT Selected Logic.eq_refl Logic.eq_refl LW RW.
 exact Adder.
Qed.
Print Assumptions actual_adder.
End CSRPortIFUJumpAdder.
