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
From NutUpdated Require Import RFPortSignedReferenceCore SignedDivisionOverflowFacts.
Module FixedDIVBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_53060;lo_module_0_stmt_53061;lo_module_0_stmt_53062;lo_module_0_stmt_53063;lo_module_0_stmt_53064;lo_module_0_stmt_53065;lo_module_0_stmt_53066;lo_module_0_stmt_53067;lo_module_0_stmt_53068;lo_module_0_stmt_53069;lo_module_0_stmt_53070;lo_module_0_stmt_53071;lo_module_0_stmt_53072;lo_module_0_stmt_53073;lo_module_0_stmt_53074;lo_module_0_stmt_53075;lo_module_0_stmt_53076;lo_module_0_stmt_53077;lo_module_0_stmt_53078;lo_module_0_stmt_53079].
Definition positions : seq nat := [::53060;53061;53062;53063;53064;53065;53066;53067;53068;53069;53070;53071;53072;53073;53074;53075;53076;53077;53078;53079].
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
End FixedDIVBindings.
Module FixedDIVCone.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size FixedDIVBindings.statements ->nth (@Sskip VarOrder.T) FixedDIVBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply FixedDIVBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) FixedDIVBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ FixedDIVBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)FixedDIVBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.


End FixedDIVCone.
Module FixedDIVTypes.



Definition frontier:seq(VarOrder.T*fgtyp):=[::(30773%num,Fuint 64);(50550%num,Fuint 64)].
Definition table:=TypeFlowCertificates.propagate_node_types FixedDIVBindings.statements(TypeFlowCertificates.frontier_type_table frontier).
Definition targets64:seq VarOrder.T := [::51564%num;51576%num;51575%num;51563%num;51571%num;51561%num;51570%num;51568%num;51569%num;51560%num;51558%num;51559%num].
Definition targets1:seq VarOrder.T := [::51562%num;51567%num;51566%num;51565%num].
Lemma checked64:TypeFlowCertificates.check_type_targets targets64(Fuint 64)table=true.
Proof. vm_compute. reflexivity. Qed.
Lemma checked1:TypeFlowCertificates.check_type_targets targets1(Fuint 1)table=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque FixedDIVBindings.statements TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma frontier_types:List.Forall(fun kv=>TE.vtyp kv.1(ActualFlatEdgeView.view_types view)=kv.2)frontier.
Proof.
 unfold frontier. repeat(apply List.Forall_cons;[apply RFShift64.wide_type;cbn[RFShift64.sources List.In];tauto|]). constructor.
Qed.
Lemma actual_types:List.Forall(TypeFlowCertificates.type_node_equation(ActualFlatEdgeView.view_types view))FixedDIVBindings.statements.
Proof.
 apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)).
 apply List.Forall_forall. move=>st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ FixedDIVBindings.source_nodes Member.
 have Pending:=FixedDIVBindings.pending st Member.
 destruct st;try discriminate Tag. exact(ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma type64 id:List.In id targets64 ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have Check:=checked64. unfold table in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier FixedDIVBindings.statements targets64(Fuint 64)(ActualFlatEdgeView.view_types view));[exact frontier_types|exact actual_types|exact Check|exact Member].
Qed.
Lemma type1 id:List.In id targets1 ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member. have Check:=checked1. unfold table in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier FixedDIVBindings.statements targets1(Fuint 1)(ActualFlatEdgeView.view_types view));[exact frontier_types|exact actual_types|exact Check|exact Member].
Qed.
End Actual.
Print Assumptions type64.
Print Assumptions type1.
End FixedDIVTypes.
Module FixedDIVMath.
Definition erroneous_minimum := SignedDivisionOverflowFacts.SignedDivisionOverflowFacts.minimum 64.
Lemma constant_width : size erroneous_minimum = 64.
Proof. reflexivity. Qed.
Definition exceptional_pair left right := (low 64 left == erroneous_minimum) && (low 64 right == ones 64).
Definition reference_calculate left right :=
 if low 64 right == zeros 64 then ones 64
 else if exceptional_pair left right then erroneous_minimum
 else ReferenceDIVCoreArithmetic.calculate left right.
Definition isa_calculate := SignedDivisionOverflowFacts.SignedDivisionOverflowFacts.quotient 64.
End FixedDIVMath.
Module FixedDIVConstants.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem comparison_constant : Store.acc 51564%num(ActualRegisterLane.lane_store view)=FixedDIVMath.erroneous_minimum.
Proof.
 have E:=FixedDIVCone.equation view 0 lo_module_0_stmt_53060 Logic.eq_refl Logic.eq_refl.
 have [_ V]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E Logic.eq_refl.
 exact V.
Qed.
Theorem result_constant : Store.acc 51564%num(ActualRegisterLane.lane_store view)=FixedDIVMath.erroneous_minimum.
Proof. exact comparison_constant. Qed.
End Actual.
End FixedDIVConstants.
Module FixedDIVSelection.






Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Definition calculate left right guard:=
 if low 64 right==zeros 64 then ones 64
 else if is_zero guard then ReferenceDIVCoreArithmetic.calculate left right else FixedDIVMath.erroneous_minimum.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 51559%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view))(Store.acc 51565%num(ActualRegisterLane.lane_store view)).
Proof.
 have E6:=FixedDIVCone.equation view 7 lo_module_0_stmt_53067 Logic.eq_refl Logic.eq_refl.
 have E7:=FixedDIVCone.equation view 8 lo_module_0_stmt_53068 Logic.eq_refl Logic.eq_refl.
 have E8:=FixedDIVCone.equation view 9 lo_module_0_stmt_53069 Logic.eq_refl Logic.eq_refl.
 have E21:=FixedDIVCone.equation view 16 lo_module_0_stmt_53076 Logic.eq_refl Logic.eq_refl.
 have E22:=FixedDIVCone.equation view 17 lo_module_0_stmt_53077 Logic.eq_refl Logic.eq_refl.
 have E23:=FixedDIVCone.equation view 19 lo_module_0_stmt_53079 Logic.eq_refl Logic.eq_refl.
 have RT:=RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T6 V6]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E6 Logic.eq_refl.
 have[T7 V7]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E7 Logic.eq_refl.
 have[T8 V8]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E8 Logic.eq_refl.
 have[T21 V21]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E21 Logic.eq_refl.
 have[T22 V22]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E22 Logic.eq_refl.
 have[T23 V23]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E23 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite RT in T6,V6.
 change(Store.acc 51571%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50550%num(ActualRegisterLane.lane_store view)))in V6.
 rewrite value_binary in V7. cbn[LoFirrtl.type_of_fexpr]in V7. rewrite T6 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V7.
 have BW:size(Store.acc 51571%num(ActualRegisterLane.lane_store view))=64 by rewrite V6 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 51562%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(Store.acc 51571%num(ActualRegisterLane.lane_store view))(zeros 64)))in V7.
 cbn[LoFirrtl.binop_bcmp]in V7. rewrite BW ?size_zeros ?maxnn ?subnn ?zext0 in V7.
 change(Store.acc 51562%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::Store.acc 51571%num(ActualRegisterLane.lane_store view)==zeros 64])in V7.
 have FitBit:forall bit,LoCircuit.LoCircuit.fit(Fuint 1)[::bit]=[::bit]by move=>[];reflexivity.
 rewrite FitBit in V7.
 change(TE.vtyp 51561%num(ActualFlatEdgeView.view_types view)=Fuint 64)in T8.
 change(Store.acc 51561%num(ActualRegisterLane.lane_store view)=ones 64)in V8.
 have CoreType:=FixedDIVTypes.type64 view 51563%num ltac:(cbn[FixedDIVTypes.targets64 List.In];tauto).
 have ResultType:=FixedDIVTypes.type64 view 51564%num ltac:(cbn[FixedDIVTypes.targets64 List.In];tauto).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V21. cbn[LoFirrtl.type_of_fexpr]in T21,V21. rewrite CoreType ResultType in T21,V21.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !zext0 in V21.
 change(Store.acc 51560%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(if ~~is_zero(Store.acc 51565%num(ActualRegisterLane.lane_store view))then Store.acc 51564%num(ActualRegisterLane.lane_store view)else Store.acc 51563%num(ActualRegisterLane.lane_store view)))in V21.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V22. cbn[LoFirrtl.type_of_fexpr]in T22,V22. rewrite T8 T21 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !zext0 in T22,V22.
 change(Store.acc 51558%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(if ~~is_zero(Store.acc 51562%num(ActualRegisterLane.lane_store view))then Store.acc 51561%num(ActualRegisterLane.lane_store view)else Store.acc 51560%num(ActualRegisterLane.lane_store view)))in V22.
 cbn[LoFirrtl.type_of_fexpr]in V23. rewrite T22 in V23.
 change(Store.acc 51559%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 51558%num(ActualRegisterLane.lane_store view)))in V23.
 rewrite V23 V22 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent V7 V8 V21 V6 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(ReferenceDIVCoreArithmetic.actual_value view)
 (FixedDIVConstants.result_constant view)/calculate.
 have KeepBad:low 64 FixedDIVMath.erroneous_minimum=FixedDIVMath.erroneous_minimum by rewrite -(FixedDIVMath.constant_width)low_size.
 case:(low 64(Store.acc 50550%num(ActualRegisterLane.lane_store view))==zeros 64);cbn[is_zero];
 case:(is_zero(Store.acc 51565%num(ActualRegisterLane.lane_store view)));rewrite ?low_ones ?KeepBad /ReferenceDIVCoreArithmetic.calculate ?(low_low _ (leqnn 64));reflexivity.
Qed.
Print Assumptions actual_value.
End FixedDIVSelection.
Module UIntForwardingFacts.
Lemma fit_one_head word : firrtl.LoCircuit.LoCircuit.fit (Fuint 1) word=[::head false word].
Proof. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. destruct word; first reflexivity. by rewrite low_cons low0. Qed.
Lemma head_andB a b : head false (andB a b)=head false a && head false b.
Proof. destruct a,b; reflexivity. Qed.
End UIntForwardingFacts.
Module FixedDIVGuard.
Module Q:=FixedDIVCone.
Module T:=FixedDIVTypes.
Module R:=FixedDIVMath.
Module V:=ActualFlatEdgeView.
Module L:=ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma compare64 sink left right l r:
 TE.vtyp left(V.view_types view)=Fuint 64 ->TE.vtyp right(V.view_types view)=Fuint 64 ->
 size l=64 ->size r=64 ->Store.acc left(L.lane_store view)=l ->Store.acc right(L.lane_store view)=r ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](V.view_types view)(L.lane_store view)sink
 (@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T left)(@Eref VarOrder.T right)) ->
 Store.acc sink(L.lane_store view)=[::l==r].
Proof.
 move=>LT RT LW RW Left Right Node.
 have[_ Value]:=P.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT RT !P.value_ref Left Right in Value.
 change(Store.acc sink(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq l r))in Value.
 cbn[LoFirrtl.binop_bcmp]in Value. rewrite LW RW ?maxnn ?subnn ?zext0 in Value.
 change(Store.acc sink(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::l==r])in Value.
 destruct(l==r);exact Value.
Qed.
Theorem actual_guard:
 Store.acc 51565%num(L.lane_store view)=[::R.exceptional_pair(Store.acc 30773%num(L.lane_store view))(Store.acc 50550%num(L.lane_store view))].
Proof.
 have E12:=Q.equation view 10 lo_module_0_stmt_53070 Logic.eq_refl Logic.eq_refl.
 have E13:=Q.equation view 11 lo_module_0_stmt_53071 Logic.eq_refl Logic.eq_refl.
 have E14:=Q.equation view 12 lo_module_0_stmt_53072 Logic.eq_refl Logic.eq_refl.
 have E15:=Q.equation view 13 lo_module_0_stmt_53073 Logic.eq_refl Logic.eq_refl.
 have E16:=Q.equation view 14 lo_module_0_stmt_53074 Logic.eq_refl Logic.eq_refl.
 have E17:=Q.equation view 15 lo_module_0_stmt_53075 Logic.eq_refl Logic.eq_refl.
 have LA:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RB:=RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[AT AV]:=P.node_legacy _ _ _ _ _ _ _ E12 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in AT,AV. rewrite LA in AT,AV.
 change(Store.acc 51570%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30773%num(L.lane_store view)))in AV.
 rewrite P.fit_uint_low in AV.
 have[CT CV]:=P.node_legacy _ _ _ _ _ _ _ E14 Logic.eq_refl.
 change(TE.vtyp 51568%num(V.view_types view)=Fuint 64)in CT.
 change(Store.acc 51568%num(L.lane_store view)=ones 64)in CV.
 have[BT BV]:=P.node_legacy _ _ _ _ _ _ _ E15 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in BT,BV. rewrite RB in BT,BV.
 change(Store.acc 51569%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50550%num(L.lane_store view)))in BV.
 rewrite P.fit_uint_low in BV.
 have LC:=T.type64 view 51564%num ltac:(cbn[T.targets64 List.In];tauto).
 have LeftCompare:=compare64 51567%num 51570%num 51564%num _ _ AT LC(size_low 64 _)(R.constant_width)AV
 (FixedDIVConstants.comparison_constant view)E13.
 have RightCompare:=compare64 51566%num 51569%num 51568%num _ _ BT CT(size_low 64 _)(size_ones 64)BV CV E16.
 have LT:=T.type1 view 51567%num ltac:(cbn[T.targets1 List.In];tauto).
 have RT:=T.type1 view 51566%num ltac:(cbn[T.targets1 List.In];tauto).
 have[_ Guard]:=P.node_legacy _ _ _ _ _ _ _ E17 Logic.eq_refl.
 rewrite value_binary in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard.
 rewrite LT RT !P.value_ref LeftCompare RightCompare in Guard.
 cbn[LoFirrtl.ebinop_op]in Guard.
 change(Store.acc 51565%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)
 (andB[::low 64(Store.acc 30773%num(L.lane_store view))==R.erroneous_minimum]
 [::low 64(Store.acc 50550%num(L.lane_store view))==ones 64]))in Guard.
 rewrite UIntForwardingFacts.fit_one_head UIntForwardingFacts.head_andB in Guard.
 exact Guard.
Qed.
Theorem actual_value:
 Store.acc 51559%num(L.lane_store view)=R.reference_calculate(Store.acc 30773%num(L.lane_store view))(Store.acc 50550%num(L.lane_store view)).
Proof.
 rewrite(FixedDIVSelection.actual_value view)
 /FixedDIVSelection.calculate actual_guard
 /R.reference_calculate.
 case:(low 64(Store.acc 50550%num(L.lane_store view))==zeros 64);
 case:(R.exceptional_pair(Store.acc 30773%num(L.lane_store view))(Store.acc 50550%num(L.lane_store view)));reflexivity.
Qed.
Theorem actual_value_unrestricted:
 Store.acc 51559%num(L.lane_store view)=R.isa_calculate(Store.acc 30773%num(L.lane_store view))(Store.acc 50550%num(L.lane_store view)).
Proof. rewrite actual_value. exact(SignedDivisionOverflowFacts.SignedDivisionOverflowFacts.reference_quotient64 _ _). Qed.
End Actual.
Print Assumptions actual_guard.
Print Assumptions actual_value.
Print Assumptions actual_value_unrestricted.
End FixedDIVGuard.
