From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTAdd64Cone DUTOperandRegisterView.
From NutProof Require ReferenceImmediateMuxSemantics DUTALUBitwise64WireTypes.
(* Independent control-generalization of the checked adder cone. All numerical
   arithmetic is reused from DUTAdd64Cone; no opcode-specific copies of its
   carry/modular mathematics are introduced. The only control is actual bit6. *)
Module DUTAddBit6Adder.
Theorem adder_contract choices phase path te s left right :
  dut_add64_driver_equations choices phase path te s ->
  TE.vtyp (41617%num) te = Fuint 7 ->
  TE.vtyp (41619%num) te = Fuint 64 ->
  TE.vtyp (41618%num) te = Fuint 64 ->
  extract 6 6(Store.acc (41617%num) s)=[::true] ->
  Store.acc (41619%num) s = left -> Store.acc (41618%num) s = right ->
  size left = 64%nat -> size right = 64%nat ->
  Store.acc (45863%num) s = [::false] /\
  Store.acc (45791%num) s = firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right /\
  to_Zpos (low 64 (Store.acc (45791%num) s)) =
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
  cbn [dut_add64_node_equation lo_module_0_stmt_16999] in H0.
  cbn [dut_add64_node_equation lo_module_0_stmt_17000] in H1.
  cbn [dut_add64_node_equation lo_module_0_stmt_17001] in H2.
  cbn [dut_add64_node_equation lo_module_0_stmt_17002] in H3.
  cbn [dut_add64_node_equation lo_module_0_stmt_17003] in H4.
  cbn [dut_add64_node_equation lo_module_0_stmt_17004] in H5.
  cbn [dut_add64_node_equation lo_module_0_stmt_17005] in H6.
  cbn [dut_add64_node_equation lo_module_0_stmt_17006] in H7.
  have [T0 V0] := dut_add64_node_legacy_value choices phase path te s _ _ H0 (Logic.eq_refl true).
  have [T1 V1] := dut_add64_node_legacy_value choices phase path te s _ _ H1 (Logic.eq_refl true).
  have [T2 V2] := dut_add64_node_legacy_value choices phase path te s _ _ H2 (Logic.eq_refl true).
  have [T3 V3] := dut_add64_node_legacy_value choices phase path te s _ _ H3 (Logic.eq_refl true).
  have [T4 V4] := dut_add64_node_legacy_value choices phase path te s _ _ H4 (Logic.eq_refl true).
  have [T5 V5] := dut_add64_node_legacy_value choices phase path te s _ _ H5 (Logic.eq_refl true).
  have [T6 V6] := dut_add64_node_legacy_value choices phase path te s _ _ H6 (Logic.eq_refl true).
  have [T7 V7] := dut_add64_node_legacy_value choices phase path te s _ _ H7 (Logic.eq_refl true).
  change (TE.vtyp (45868%num) te = Fuint 1) in T0.
  change (Store.acc (45868%num) s = DAC.fit (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 6 6) (TE.vtyp (41617%num) te) (Store.acc (41617%num) s))) in V0.
  rewrite FuncType in V0.
  change(Store.acc 45868%num s=DAC.fit(Fuint 1)(extract 6 6(Store.acc 41617%num s)))in V0.
  rewrite Selected in V0.
  change (Store.acc (45868%num) s = [::true]) in V0.
  change (TE.vtyp (45863%num) te = Fuint 1) in T1.
  change (Store.acc (45863%num) s = DAC.fit (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (TE.vtyp (45868%num) te) (Fuint 1)
      (Store.acc (45868%num) s) [::false])) in V1.
  rewrite T0 V0 in V1.
  change (Store.acc (45863%num) s = [::false]) in V1.
  change (TE.vtyp (45867%num) te = Fuint 1) in T2.
  change (Store.acc (45867%num) s = DAC.fit (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 0 0) (TE.vtyp (45863%num) te) (Store.acc (45863%num) s))) in V2.
  rewrite T1 V1 in V2.
  change (Store.acc (45867%num) s = [::false]) in V2.
  change (TE.vtyp (45866%num) te = Fuint 64) in T3.
  change (Store.acc (45866%num) s = DAC.fit (Fuint 64)
    (if ~~ is_zero (Store.acc (45867%num) s) then ones 64 else zeros 64)) in V3.
  rewrite V2 in V3.
  change (Store.acc (45866%num) s = zeros 64) in V3.
  change (TE.vtyp (45865%num) te = firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr
    (@Eprim_binop VarOrder.T Bxor (@Eref VarOrder.T (41618%num))
      (@Eref VarOrder.T (45866%num))) te) in T4.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T4. rewrite RightType T3 in T4.
  change (TE.vtyp (45865%num) te = Fuint 64) in T4.
  change (Store.acc (45865%num) s = DAC.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Bxor
      (@Eref VarOrder.T (41618%num)) (@Eref VarOrder.T (45866%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bxor (TE.vtyp (41618%num) te) (TE.vtyp (45866%num) te)
      (Store.acc (41618%num) s) (Store.acc (45866%num) s))) in V4.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V4. rewrite RightType T3 RightValue V3 in V4.
  change (Store.acc (45865%num) s = DAC.fit (Fuint 64)
    (xorB (zext 0 right) (zext 0 (zeros 64)))) in V4.
  rewrite !zext0 in V4.
  have XorZero : xorB right (zeros 64) = right.
  { by rewrite -RightSize xorBC xor0B. }
  rewrite XorZero (dut_fit_at_width _ _ RightSize) in V4.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T5. rewrite LeftType T4 in T5.
  change (TE.vtyp (45864%num) te = Fuint 65) in T5.
  change (Store.acc (45864%num) s = DAC.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Badd
      (@Eref VarOrder.T (41619%num)) (@Eref VarOrder.T (45865%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Badd (TE.vtyp (41619%num) te) (TE.vtyp (45865%num) te)
      (Store.acc (41619%num) s) (Store.acc (45865%num) s))) in V5.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V5. rewrite LeftType T4 LeftValue V4 in V5.
  change (Store.acc (45864%num) s = DAC.fit (Fuint 65) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right)) in V5.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T6. rewrite T5 T1 in T6.
  change (TE.vtyp (45862%num) te = Fuint 66) in T6.
  change (Store.acc (45862%num) s = DAC.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Badd
      (@Eref VarOrder.T (45864%num)) (@Eref VarOrder.T (45863%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Badd (TE.vtyp (45864%num) te) (TE.vtyp (45863%num) te)
      (Store.acc (45864%num) s) (Store.acc (45863%num) s))) in V6.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V6. rewrite T5 T1 V5 V1 in V6.
  change (Store.acc (45862%num) s = DAC.fit (Fuint 66)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext (DAC.fit (Fuint 65) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right)) [::false])) in V6.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T7. rewrite T6 in T7.
  change (TE.vtyp (45791%num) te = Fuint 65) in T7.
  change (Store.acc (45791%num) s = DAC.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (45862%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Utail 1) (TE.vtyp (45862%num) te) (Store.acc (45862%num) s))) in V7.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V7. rewrite T6 V6 in V7.
  change (Store.acc (45791%num) s = dut_add64_extended_path left right) in V7.
  rewrite (dut_add64_extended_path_correct _ _ LeftSize RightSize) in V7.
  split; [exact V1|]. split; [exact V7|].
  rewrite V7. exact (dut_add64_modular_value left right).
Qed.
Theorem actual_adder {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 extract 6 6(Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true] ->
 Store.acc 45791%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoFirrtl.addB_ext
 (Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store view))
 (Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Selected.
 have Equations:dut_add64_driver_equations choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { unfold dut_add64_driver_equations,dut_add64_cone_stmts.
   apply List.Forall_cons;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(132,103)45868%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(132,104)45863%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(132,105)45867%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(132,106)45866%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(132,107)45865%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(132,108)45864%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(132,109)45862%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(132,110)45791%num _ Logic.eq_refl Logic.eq_refl).
   constructor. }
 have FT:=DUTALUBitwise64WireTypes.DUTALUBitwise64WireTypes.field_type view 41617%num(Fuint 7)ltac:(cbn[DUTALUBitwise64WireTypes.DUTALUBitwise64WireTypes.typed_fields List.In];tauto).
 have LT:=DUTALUBitwise64WireTypes.DUTALUBitwise64WireTypes.field_type view 41619%num(Fuint 64)ltac:(cbn[DUTALUBitwise64WireTypes.DUTALUBitwise64WireTypes.typed_fields List.In];tauto).
 have RT:=DUTALUBitwise64WireTypes.DUTALUBitwise64WireTypes.field_type view 41618%num(Fuint 64)ltac:(cbn[DUTALUBitwise64WireTypes.DUTALUBitwise64WireTypes.typed_fields List.In];tauto).
 have LW:size(Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite(dut_operand_41619_from_register choices phase previous inputs states view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have RW:size(Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite(dut_operand_41618_from_register choices phase previous inputs states view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[_[Adder _]]:=adder_contract choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Equations FT LT RT Selected Logic.eq_refl Logic.eq_refl LW RW.
 exact Adder.
Qed.
Print Assumptions actual_adder.
End DUTAddBit6Adder.
