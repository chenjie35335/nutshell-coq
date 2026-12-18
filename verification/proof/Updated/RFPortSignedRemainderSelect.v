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
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutUpdated Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutUpdated Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutUpdated Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutUpdated Require Import RFPortSignedReferenceCore RFPortSignedReferenceSelect.
Module FixedREMBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_53307;lo_module_0_stmt_53308;lo_module_0_stmt_53309;lo_module_0_stmt_53310;lo_module_0_stmt_53311;lo_module_0_stmt_53312;lo_module_0_stmt_53313;lo_module_0_stmt_53314;lo_module_0_stmt_53315;lo_module_0_stmt_53316;lo_module_0_stmt_53317;lo_module_0_stmt_53318;lo_module_0_stmt_53319;lo_module_0_stmt_53320;lo_module_0_stmt_53321;lo_module_0_stmt_53322;lo_module_0_stmt_53323;lo_module_0_stmt_53324;lo_module_0_stmt_53325;lo_module_0_stmt_53326].
Definition positions : seq nat := [::53307;53308;53309;53310;53311;53312;53313;53314;53315;53316;53317;53318;53319;53320;53321;53322;53323;53324;53325;53326].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all DUTALUBitwise64Bindings.x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.
Print Assumptions pending.

Lemma source_nodes : all RFMultiply.is_node statements=true.
Proof. vm_compute. reflexivity. Qed.
End FixedREMBindings.
Module FixedREMCone.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size FixedREMBindings.statements ->nth (@Sskip VarOrder.T) FixedREMBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply FixedREMBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) FixedREMBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ FixedREMBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)FixedREMBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.


End FixedREMCone.
Module FixedREMTypes.



Definition frontier:seq(VarOrder.T*fgtyp):=[::(30773%num,Fuint 64);(50550%num,Fuint 64)].
Definition table:=TypeFlowCertificates.propagate_node_types FixedREMBindings.statements(TypeFlowCertificates.frontier_type_table frontier).
Definition targets64:seq VarOrder.T:=[::51310%num;51308%num;51307%num;51305%num;51306%num;51314%num;51315%num].
Definition targets1:seq VarOrder.T:=[::51309%num;51311%num;51312%num].
Lemma checked64:TypeFlowCertificates.check_type_targets targets64(Fuint 64)table=true.
Proof. vm_compute. reflexivity. Qed.
Lemma checked1:TypeFlowCertificates.check_type_targets targets1(Fuint 1)table=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque FixedREMBindings.statements TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma frontier_types:List.Forall(fun kv=>TE.vtyp kv.1(ActualFlatEdgeView.view_types view)=kv.2)frontier.
Proof.
 unfold frontier. repeat(apply List.Forall_cons;[apply RFShift64.wide_type;cbn[RFShift64.sources List.In];tauto|]). constructor.
Qed.
Lemma actual_types:List.Forall(TypeFlowCertificates.type_node_equation(ActualFlatEdgeView.view_types view))FixedREMBindings.statements.
Proof.
 apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)).
 apply List.Forall_forall. move=>st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ FixedREMBindings.source_nodes Member.
 have Pending:=FixedREMBindings.pending st Member.
 destruct st;try discriminate Tag. exact(ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma type64 id:List.In id targets64 ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have Check:=checked64. unfold table in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier FixedREMBindings.statements targets64(Fuint 64)(ActualFlatEdgeView.view_types view));[exact frontier_types|exact actual_types|exact Check|exact Member].
Qed.
Lemma type1 id:List.In id targets1 ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member. have Check:=checked1. unfold table in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier FixedREMBindings.statements targets1(Fuint 1)(ActualFlatEdgeView.view_types view));[exact frontier_types|exact actual_types|exact Check|exact Member].
Qed.
End Actual.
Print Assumptions type64.
Print Assumptions type1.
End FixedREMTypes.
Module FixedREMSelection.





Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Definition calculate left right guard:=
 if low 64 right==zeros 64 then low 64 left
 else if is_zero guard then ReferenceREMCoreArithmetic.calculate left right else zeros 64.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 51306%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view))(Store.acc 51311%num(ActualRegisterLane.lane_store view)).
Proof.
 have E6:=FixedREMCone.equation view 7 lo_module_0_stmt_53314 Logic.eq_refl Logic.eq_refl.
 have E7:=FixedREMCone.equation view 8 lo_module_0_stmt_53315 Logic.eq_refl Logic.eq_refl.
 have E17:=FixedREMCone.equation view 15 lo_module_0_stmt_53322 Logic.eq_refl Logic.eq_refl.
 have E18:=FixedREMCone.equation view 16 lo_module_0_stmt_53323 Logic.eq_refl Logic.eq_refl.
 have E19:=FixedREMCone.equation view 17 lo_module_0_stmt_53324 Logic.eq_refl Logic.eq_refl.
 have E20:=FixedREMCone.equation view 19 lo_module_0_stmt_53326 Logic.eq_refl Logic.eq_refl.
 have LT:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RT:=RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T6 V6]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E6 Logic.eq_refl.
 have[T7 V7]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E7 Logic.eq_refl.
 have[T17 V17]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E17 Logic.eq_refl.
 have[T18 V18]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E18 Logic.eq_refl.
 have[T19 V19]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E19 Logic.eq_refl.
 have[T20 V20]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E20 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite RT in T6,V6.
 change(Store.acc 51318%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50550%num(ActualRegisterLane.lane_store view)))in V6.
 rewrite value_binary in V7. cbn[LoFirrtl.type_of_fexpr]in V7. rewrite T6 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V7.
 have BW:size(Store.acc 51318%num(ActualRegisterLane.lane_store view))=64 by rewrite V6 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 51309%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(Store.acc 51318%num(ActualRegisterLane.lane_store view))(zeros 64)))in V7.
 cbn[LoFirrtl.binop_bcmp]in V7. rewrite BW ?size_zeros ?maxnn ?subnn ?zext0 in V7.
 change(Store.acc 51309%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::Store.acc 51318%num(ActualRegisterLane.lane_store view)==zeros 64])in V7.
 have FitBit:forall bit,LoCircuit.LoCircuit.fit(Fuint 1)[::bit]=[::bit]by move=>[];reflexivity.
 rewrite FitBit in V7.
 have CoreType:=FixedREMTypes.type64 view 51310%num ltac:(cbn[FixedREMTypes.targets64 List.In];tauto).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V17. cbn[LoFirrtl.type_of_fexpr]in T17,V17. rewrite CoreType in T17,V17.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal !zext0 in V17.
 change(Store.acc 51307%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(if ~~is_zero(Store.acc 51311%num(ActualRegisterLane.lane_store view))then zeros 64 else Store.acc 51310%num(ActualRegisterLane.lane_store view)))in V17.
 cbn[LoFirrtl.type_of_fexpr]in T18,V18. rewrite LT in T18,V18.
 change(Store.acc 51308%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30773%num(ActualRegisterLane.lane_store view)))in V18.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V19. cbn[LoFirrtl.type_of_fexpr]in T19,V19. rewrite T18 T17 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !zext0 in T19,V19.
 change(Store.acc 51305%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(if ~~is_zero(Store.acc 51309%num(ActualRegisterLane.lane_store view))then Store.acc 51308%num(ActualRegisterLane.lane_store view)else Store.acc 51307%num(ActualRegisterLane.lane_store view)))in V19.
 cbn[LoFirrtl.type_of_fexpr]in V20. rewrite T19 in V20.
 change(Store.acc 51306%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 51305%num(ActualRegisterLane.lane_store view)))in V20.
 rewrite V20 V19 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent V7 V18 V17 V6 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(ReferenceREMCoreArithmetic.actual_value view)/calculate.
 case:(low 64(Store.acc 50550%num(ActualRegisterLane.lane_store view))==zeros 64);cbn[is_zero];
 case:(is_zero(Store.acc 51311%num(ActualRegisterLane.lane_store view)));rewrite ?low_zeros /ReferenceREMCoreArithmetic.calculate ?(low_low _ (leqnn 64));reflexivity.
Qed.
Print Assumptions actual_value.
End FixedREMSelection.
Module FixedRemainderZeroCases.
Lemma divisor_zero left:sremB left(zeros 64)=left.
Proof.
 rewrite /sremB absB_zeros udivB0.
 change((if msb left then negB(absB left)else absB left)=left).
 rewrite /absB. case:(msb left);first exact(negB_involutive left).
 reflexivity.
Qed.
Lemma divisor_minus_one left:size left=64 ->sremB left(ones 64)=zeros 64.
Proof.
 move=>Width.
 have Larger:1<size left by rewrite Width.
 have Same:size left=size(ones 64)by rewrite Width size_ones.
 have Value:=@to_Z_sremB_full left (ones 64) Larger Same.
 have Minus:to_Z(ones 64)=(-1)%Z by vm_compute.
 rewrite Minus in Value.
 rewrite (Z.rem_opp_r' (to_Z left) 1) Z.rem_1_r in Value.
 have Zero:=to_Z0 Value. by rewrite size_sremB Width in Zero.
Qed.
(* The reference's erroneous signed-DIV overflow comparison also appears in
   REM, but its selected zero is correct for every dividend when rs2=-1. *)
Theorem extra_overflow_guard_harmless left right guard:
 size left=64 ->(guard=true ->right=ones 64) ->
 (if guard then zeros 64 else low 64(sremB left right))=low 64(sremB left right).
Proof.
 move=>Width Guard. case G:guard;last reflexivity.
 rewrite(Guard G)(divisor_minus_one left Width).
 by rewrite low_zeros.
Qed.
Print Assumptions divisor_zero.
Print Assumptions divisor_minus_one.
Print Assumptions extra_overflow_guard_harmless.
End FixedRemainderZeroCases.
Module FixedREMGuard.





Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem active_guard_minus_one:
 is_zero(Store.acc 51311%num(ActualRegisterLane.lane_store view))=false ->
 low 64(Store.acc 50550%num(ActualRegisterLane.lane_store view))=ones 64.
Proof.
 move=>Active.
 have EL:=FixedREMCone.equation view 10 lo_module_0_stmt_53317 Logic.eq_refl Logic.eq_refl.
 have EC:=FixedREMCone.equation view 11 lo_module_0_stmt_53318 Logic.eq_refl Logic.eq_refl.
 have ER:=FixedREMCone.equation view 12 lo_module_0_stmt_53319 Logic.eq_refl Logic.eq_refl.
 have EE:=FixedREMCone.equation view 13 lo_module_0_stmt_53320 Logic.eq_refl Logic.eq_refl.
 have EG:=FixedREMCone.equation view 14 lo_module_0_stmt_53321 Logic.eq_refl Logic.eq_refl.
 have[LT _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ EL Logic.eq_refl.
 change(TE.vtyp 51313%num(ActualFlatEdgeView.view_types view)=Fuint 1)in LT.
 have RT:=FixedREMTypes.type1 view 51312%num ltac:(cbn[FixedREMTypes.targets1 List.In];tauto).
 have[_ Guard]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ EG Logic.eq_refl.
 rewrite value_binary in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard.
 rewrite LT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Guard.
 cbn[LoFirrtl.ebinop_op]in Guard. rewrite !zext0 in Guard.
 change(Store.acc 51311%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc 51313%num(ActualRegisterLane.lane_store view))(Store.acc 51312%num(ActualRegisterLane.lane_store view))))in Guard.
 rewrite UIntForwardingFacts.fit_one_head UIntForwardingFacts.head_andB in Guard.
 have Conjunction:(head false(Store.acc 51313%num(ActualRegisterLane.lane_store view)) &&head false(Store.acc 51312%num(ActualRegisterLane.lane_store view)))=true.
 { rewrite Guard in Active. case C:(head false(Store.acc 51313%num(ActualRegisterLane.lane_store view)) &&head false(Store.acc 51312%num(ActualRegisterLane.lane_store view)));first reflexivity.
   rewrite C in Active. discriminate Active. }
 have/andP[_ RightOn]:=Conjunction.
 have[CT CV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ EC Logic.eq_refl.
 change(Store.acc 51314%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(ones 64))in CV.
 have Constant:Store.acc 51314%num(ActualRegisterLane.lane_store view)=ones 64.
 { rewrite CV. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_ones 64). }
 have RType:=RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[AT AV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ ER Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in AT,AV. rewrite RType in AT,AV.
 change(Store.acc 51315%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50550%num(ActualRegisterLane.lane_store view)))in AV.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in AV.
 have[_ Compare]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ EE Logic.eq_refl.
 rewrite value_binary in Compare. cbn[LoFirrtl.type_of_fexpr]in Compare.
 have CTyp:=FixedREMTypes.type64 view 51314%num ltac:(cbn[FixedREMTypes.targets64 List.In];tauto).
 rewrite AT CTyp !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Constant AV in Compare.
 change(Store.acc 51312%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(low 64(Store.acc 50550%num(ActualRegisterLane.lane_store view)))(ones 64)))in Compare.
 cbn[LoFirrtl.binop_bcmp]in Compare. rewrite !size_low !size_ones ?maxnn ?subnn ?zext0 in Compare.
 change(Store.acc 51312%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::low 64(Store.acc 50550%num(ActualRegisterLane.lane_store view))==ones 64])in Compare.
 rewrite UIntForwardingFacts.fit_one_head in Compare.
 rewrite Compare in RightOn. cbn in RightOn. apply/eqP. exact RightOn.
Qed.
Theorem actual_value:
 Store.acc 51306%num(ActualRegisterLane.lane_store view)=ReferenceREMCoreArithmetic.calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 rewrite(FixedREMSelection.actual_value view)/FixedREMSelection.calculate.
 case Zero:(low 64(Store.acc 50550%num(ActualRegisterLane.lane_store view))==zeros 64).
 - have Word:low 64(Store.acc 50550%num(ActualRegisterLane.lane_store view))=zeros 64 by apply/eqP;exact Zero.
   rewrite /ReferenceREMCoreArithmetic.calculate Word FixedRemainderZeroCases.divisor_zero.
   by rewrite (low_low _ (leqnn 64)).
 - case Guard:(is_zero(Store.acc 51311%num(ActualRegisterLane.lane_store view)));first reflexivity.
   have Minus:=active_guard_minus_one Guard.
   rewrite /ReferenceREMCoreArithmetic.calculate Minus(FixedRemainderZeroCases.divisor_minus_one _ (size_low 64 _)).
   by rewrite low_zeros.
Qed.
End Actual.
Print Assumptions active_guard_minus_one.
Print Assumptions actual_value.
End FixedREMGuard.
