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
From NutUpdated Require Import RFPortDivUnsignedWord RFPortSignedReferenceSelect.
From NutProof Require SignedWordQuotientAgreement SignedWordRemainderZeroCases SignedWordOverflowConstant.
Module ReferenceDIVWActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_53675;lo_module_0_stmt_53676;lo_module_0_stmt_53677;lo_module_0_stmt_53678;lo_module_0_stmt_53679;lo_module_0_stmt_53680;lo_module_0_stmt_53681;lo_module_0_stmt_53682;lo_module_0_stmt_53683;lo_module_0_stmt_53684;lo_module_0_stmt_53685;lo_module_0_stmt_53686;lo_module_0_stmt_53687;lo_module_0_stmt_53688;lo_module_0_stmt_53689;lo_module_0_stmt_53690;lo_module_0_stmt_53691;lo_module_0_stmt_53692;lo_module_0_stmt_53693;lo_module_0_stmt_53694;lo_module_0_stmt_53695;lo_module_0_stmt_53697].
Definition positions : seq nat := [::53675;53676;53677;53678;53679;53680;53681;53682;53683;53684;53685;53686;53687;53688;53689;53690;53691;53692;53693;53694;53695;53697].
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
End ReferenceDIVWActualBindings.
Module ReferenceDIVWCoreArithmetic.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceDIVWActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceDIVWActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceDIVWActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceDIVWActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceDIVWActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceDIVWActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.

Definition calculate left right:=low 32(sdivB(low 32 left)(low 32 right)).
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 50934%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_53675 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_53676 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_53677 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_53678 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 5 lo_module_0_stmt_53680 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 6 lo_module_0_stmt_53681 Logic.eq_refl Logic.eq_refl.
 have E6:=equation view 7 lo_module_0_stmt_53682 Logic.eq_refl Logic.eq_refl.
 have E7:=equation view 8 lo_module_0_stmt_53683 Logic.eq_refl Logic.eq_refl.
 have LT:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RT:=RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 have[T6 V6]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E6 Logic.eq_refl.
 have[T7 V7]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E7 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0.
 change(Store.acc 50946%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30773%num(ActualRegisterLane.lane_store view)))in V0.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite RT in T2,V2.
 change(Store.acc 50945%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50550%num(ActualRegisterLane.lane_store view)))in V2.
 cbn[LoFirrtl.type_of_fexpr]in T1,T3.
 change(Store.acc 50941%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 50946%num(ActualRegisterLane.lane_store view))))in V1.
 change(Store.acc 50940%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 50945%num(ActualRegisterLane.lane_store view))))in V3.
 have LS:size(Store.acc 50941%num(ActualRegisterLane.lane_store view))=32 by rewrite V1 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have RS:size(Store.acc 50940%num(ActualRegisterLane.lane_store view))=32 by rewrite V3 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T1 in T4,V4.
 cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T3 in T5,V5.
 change(Store.acc 50944%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 32)(Store.acc 50941%num(ActualRegisterLane.lane_store view)))in V4.
 change(Store.acc 50943%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 32)(Store.acc 50940%num(ActualRegisterLane.lane_store view)))in V5.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ LS)in V4. rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ RS)in V5.
 rewrite LoExpressionFacts.value_binary in V6. cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T4 T5 in T6,V6.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V6.
 change(Store.acc 50942%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 33)(sext 1(sdivB(Store.acc 50944%num(ActualRegisterLane.lane_store view))(Store.acc 50943%num(ActualRegisterLane.lane_store view)))))in V6.
 have PS:size(sext 1(sdivB(Store.acc 50944%num(ActualRegisterLane.lane_store view))(Store.acc 50943%num(ActualRegisterLane.lane_store view))))=33 by rewrite size_sext size_sdivB V4 LS.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ PS)in V6.
 cbn[LoFirrtl.type_of_fexpr]in V7.
 change(Store.acc 50934%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 50942%num(ActualRegisterLane.lane_store view))))in V7.
 rewrite -(@low_as_extract 32 _ Logic.eq_refl)in V7.
 rewrite V7 V6 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 32)) V4 V5 V1 V3 V0 V2 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite -!(@low_as_extract 32 _ Logic.eq_refl) !(low_low _ (Logic.eq_refl true:32<=64)) !low_low /calculate;try reflexivity. all: try reflexivity.
 have SW:size(sdivB(low 32(Store.acc 30773%num(ActualRegisterLane.lane_store view)))(low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view))))=32 by rewrite size_sdivB size_low.
 have Keep:=low_size(sdivB(low 32(Store.acc 30773%num(ActualRegisterLane.lane_store view)))(low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view)))).
 rewrite SW in Keep.
 by rewrite /sext (@low_size_cat 32 _ _ SW) Keep.
Qed.
Print Assumptions actual_value.
End ReferenceDIVWCoreArithmetic.
Module ReferenceDIVWActualTypes.

Definition frontier:seq(VarOrder.T*fgtyp):=[::(30773%num,Fuint 64);(50550%num,Fuint 64)].
Definition table:=TypeFlowCertificates.propagate_node_types ReferenceDIVWActualBindings.statements(TypeFlowCertificates.frontier_type_table frontier).
Definition targets64:seq VarOrder.T:=[::50946%num;50945%num;50925%num;50926%num].
Definition targets1:seq VarOrder.T:=[::50933%num;50938%num;50937%num;50936%num;50930%num;50929%num].
Definition targets32:seq VarOrder.T:=[::50941%num;50940%num;50934%num;50935%num;50939%num;50931%num;50927%num;50928%num;50932%num].
Lemma checked32:TypeFlowCertificates.check_type_targets targets32(Fuint 32)table=true.
Proof. vm_compute. reflexivity. Qed.
Lemma checked64:TypeFlowCertificates.check_type_targets targets64(Fuint 64)table=true.
Proof. vm_compute. reflexivity. Qed.
Lemma checked1:TypeFlowCertificates.check_type_targets targets1(Fuint 1)table=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque ReferenceDIVWActualBindings.statements TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma frontier_types:List.Forall(fun kv=>TE.vtyp kv.1(ActualFlatEdgeView.view_types view)=kv.2)frontier.
Proof.
 unfold frontier. repeat(apply List.Forall_cons;[apply RFShift64.wide_type;cbn[RFShift64.sources List.In];tauto|]). constructor.
Qed.
Lemma actual_types:List.Forall(TypeFlowCertificates.type_node_equation(ActualFlatEdgeView.view_types view))ReferenceDIVWActualBindings.statements.
Proof.
 apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)).
 apply List.Forall_forall. move=>st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceDIVWActualBindings.source_nodes Member.
 have Pending:=ReferenceDIVWActualBindings.pending st Member.
 destruct st;try discriminate Tag. exact(ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma type64 id:List.In id targets64 ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have Check:=checked64. unfold table in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier ReferenceDIVWActualBindings.statements targets64(Fuint 64)(ActualFlatEdgeView.view_types view));[exact frontier_types|exact actual_types|exact Check|exact Member].
Qed.
Lemma type1 id:List.In id targets1 ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member. have Check:=checked1. unfold table in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier ReferenceDIVWActualBindings.statements targets1(Fuint 1)(ActualFlatEdgeView.view_types view));[exact frontier_types|exact actual_types|exact Check|exact Member].
Qed.
Lemma type32 id:List.In id targets32 ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 32.
Proof.
 move=>Member. have Check:=checked32. unfold table in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier ReferenceDIVWActualBindings.statements targets32(Fuint 32)(ActualFlatEdgeView.view_types view));[exact frontier_types|exact actual_types|exact Check|exact Member].
Qed.
End Actual.
Print Assumptions type32.
Print Assumptions type64.
Print Assumptions type1.
End ReferenceDIVWActualTypes.
Module ReferenceDIVWOperands.

Local Opaque TE.vtyp.
Theorem actual_inputs {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 50941%num(ActualRegisterLane.lane_store view)=low 32(Store.acc 30773%num(ActualRegisterLane.lane_store view)) /\
 Store.acc 50940%num(ActualRegisterLane.lane_store view)=low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=ReferenceDIVWCoreArithmetic.equation view 0 lo_module_0_stmt_53675 Logic.eq_refl Logic.eq_refl.
 have E1:=ReferenceDIVWCoreArithmetic.equation view 1 lo_module_0_stmt_53676 Logic.eq_refl Logic.eq_refl.
 have E2:=ReferenceDIVWCoreArithmetic.equation view 2 lo_module_0_stmt_53677 Logic.eq_refl Logic.eq_refl.
 have E3:=ReferenceDIVWCoreArithmetic.equation view 3 lo_module_0_stmt_53678 Logic.eq_refl Logic.eq_refl.
 have LT:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RT:=RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E3 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite RT in T2,V2.
 change(Store.acc 50946%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30773%num(ActualRegisterLane.lane_store view)))in V0.
 change(Store.acc 50945%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50550%num(ActualRegisterLane.lane_store view)))in V2.
 change(Store.acc 50941%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 50946%num(ActualRegisterLane.lane_store view))))in V1.
 change(Store.acc 50940%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 50945%num(ActualRegisterLane.lane_store view))))in V3.
 split;[rewrite V1 V0|rewrite V3 V2];
 rewrite(Word32SignExtensionCone.fit_extract 32 31 0 _ Logic.eq_refl) -(@low_as_extract 32 _ Logic.eq_refl) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low;
 exact(low_low _ (Logic.eq_refl true:32<=64)).
Qed.
Print Assumptions actual_inputs.
End ReferenceDIVWOperands.
(* The two old minimum computations now share one typed cast literal. *)
Module ReferenceDIVWOverflowConstants.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem comparison_constant:Store.acc 50935%num(ActualRegisterLane.lane_store view)=NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.min_word.
Proof.
 have E:=ReferenceDIVWCoreArithmetic.equation view 4 lo_module_0_stmt_53679 Logic.eq_refl Logic.eq_refl.
 have [_ V]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E Logic.eq_refl.
 exact V.
Qed.
Theorem result_constant:Store.acc 50935%num(ActualRegisterLane.lane_store view)=NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.min_word.
Proof. exact comparison_constant. Qed.
End Actual.
End ReferenceDIVWOverflowConstants.
Module ReferenceDIVWActualSelection.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Definition core left right guard:=if low 32 right==zeros 32 then ones 32
 else if is_zero guard then ReferenceDIVWCoreArithmetic.calculate left right else NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.min_word.
Definition calculate left right guard:=NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(core left right guard).
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 50926%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view))(Store.acc 50936%num(ActualRegisterLane.lane_store view)).
Proof.
 have E9:=ReferenceDIVWCoreArithmetic.equation view 10 lo_module_0_stmt_53685 Logic.eq_refl Logic.eq_refl.
 have E8:=ReferenceDIVWCoreArithmetic.equation view 9 lo_module_0_stmt_53684 Logic.eq_refl Logic.eq_refl.
 have E20:=ReferenceDIVWCoreArithmetic.equation view 15 lo_module_0_stmt_53690 Logic.eq_refl Logic.eq_refl.
 have E21:=ReferenceDIVWCoreArithmetic.equation view 16 lo_module_0_stmt_53691 Logic.eq_refl Logic.eq_refl.
 have E22:=ReferenceDIVWCoreArithmetic.equation view 17 lo_module_0_stmt_53692 Logic.eq_refl Logic.eq_refl.
 have E23:=ReferenceDIVWCoreArithmetic.equation view 18 lo_module_0_stmt_53693 Logic.eq_refl Logic.eq_refl.
 have E24:=ReferenceDIVWCoreArithmetic.equation view 19 lo_module_0_stmt_53694 Logic.eq_refl Logic.eq_refl.
 have E25:=ReferenceDIVWCoreArithmetic.equation view 20 lo_module_0_stmt_53695 Logic.eq_refl Logic.eq_refl.
 have E26:=ReferenceDIVWCoreArithmetic.equation view 21 lo_module_0_stmt_53697 Logic.eq_refl Logic.eq_refl.
 have[Left Right]:=ReferenceDIVWOperands.actual_inputs view.
 have AType:=ReferenceDIVWActualTypes.type32 view 50941%num ltac:(cbn[ReferenceDIVWActualTypes.targets32 List.In];tauto).
 have BType:=ReferenceDIVWActualTypes.type32 view 50940%num ltac:(cbn[ReferenceDIVWActualTypes.targets32 List.In];tauto).
 have CoreType:=ReferenceDIVWActualTypes.type32 view 50934%num ltac:(cbn[ReferenceDIVWActualTypes.targets32 List.In];tauto).
 have[T9 V9]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E9 Logic.eq_refl.
 change(TE.vtyp 50932%num(ActualFlatEdgeView.view_types view)=Fuint 32)in T9.
 change(Store.acc 50932%num(ActualRegisterLane.lane_store view)=ones 32)in V9.
 have ResultType:=ReferenceDIVWActualTypes.type32 view 50935%num ltac:(cbn[ReferenceDIVWActualTypes.targets32 List.In];tauto).
 have[T8 V8]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E8 Logic.eq_refl.
 have[T20 V20]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E20 Logic.eq_refl.
 have[T21 V21]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E21 Logic.eq_refl.
 rewrite value_binary in V8. cbn[LoFirrtl.type_of_fexpr]in V8. rewrite BType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V8.
 change(Store.acc 50933%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(Store.acc 50940%num(ActualRegisterLane.lane_store view))(zeros 32)))in V8.
 cbn[LoFirrtl.binop_bcmp]in V8. rewrite Right !size_low !size_zeros ?maxnn ?subnn ?zext0 in V8.
 change(Store.acc 50933%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view))==zeros 32])in V8.
 have FitBit:forall bit,LoCircuit.LoCircuit.fit(Fuint 1)[::bit]=[::bit]by move=>[];reflexivity.
 rewrite FitBit in V8.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V20. cbn[LoFirrtl.type_of_fexpr]in T20,V20. rewrite ResultType CoreType in T20,V20.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !zext0 in V20.
 change(Store.acc 50931%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(if ~~is_zero(Store.acc 50936%num(ActualRegisterLane.lane_store view))then Store.acc 50935%num(ActualRegisterLane.lane_store view)else Store.acc 50934%num(ActualRegisterLane.lane_store view)))in V20.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V21. cbn[LoFirrtl.type_of_fexpr]in T21,V21. rewrite T9 T20 in T21,V21. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !zext0 in V21.
 change(Store.acc 50927%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(if ~~is_zero(Store.acc 50933%num(ActualRegisterLane.lane_store view))then Store.acc 50932%num(ActualRegisterLane.lane_store view)else Store.acc 50931%num(ActualRegisterLane.lane_store view)))in V21.
 have CoreWidth:size(Store.acc 50927%num(ActualRegisterLane.lane_store view))=32 by rewrite V21 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[ExtendedType ExtendedValue]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)50927%num 50930%num 50929%num 50928%num 50925%num T21 CoreWidth E22 E23 E24 E25.
 have[_ Final]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E26 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Final. rewrite ExtendedType in Final.
 change(Store.acc 50926%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50925%num(ActualRegisterLane.lane_store view)))in Final.
 rewrite Final ExtendedValue NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.low64 V21 V8 V20 V9(ReferenceDIVWCoreArithmetic.actual_value view)(ReferenceDIVWOverflowConstants.result_constant view)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /calculate /core.
 have MinKeep:low 32 NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.min_word=NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.min_word by rewrite -(NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.minimum_width)low_size.
 case:(low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view))==zeros 32);cbn[is_zero];
 case:(is_zero(Store.acc 50936%num(ActualRegisterLane.lane_store view)));rewrite ?low_ones ?MinKeep /ReferenceDIVWCoreArithmetic.calculate ?(low_low _ (leqnn 32));reflexivity.
Qed.
Print Assumptions actual_value.
End ReferenceDIVWActualSelection.
Module ReferenceDIVWActualGuard.

Definition exceptional_pair left right:=(low 32 left==NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.min_word)&&(low 32 right==ones 32).
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma compare32 sink left right l r:
 TE.vtyp left(ActualFlatEdgeView.view_types view)=Fuint 32 ->TE.vtyp right(ActualFlatEdgeView.view_types view)=Fuint 32 ->
 size l=32 ->size r=32 ->Store.acc left(ActualRegisterLane.lane_store view)=l ->Store.acc right(ActualRegisterLane.lane_store view)=r ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)sink
 (@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T left)(@Eref VarOrder.T right)) ->
 Store.acc sink(ActualRegisterLane.lane_store view)=[::l==r].
Proof.
 move=>LT RT LW RW Left Right Node.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Left Right in Value.
 change(Store.acc sink(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq l r))in Value.
 cbn[LoFirrtl.binop_bcmp]in Value. rewrite LW RW ?maxnn ?subnn ?zext0 in Value.
 change(Store.acc sink(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::l==r])in Value.
 destruct(l==r);exact Value.
Qed.
Theorem actual_guard:
 Store.acc 50936%num(ActualRegisterLane.lane_store view)=[::exceptional_pair(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view))].
Proof.
 have EL:=ReferenceDIVWCoreArithmetic.equation view 11 lo_module_0_stmt_53686 Logic.eq_refl Logic.eq_refl.
 have EC:=ReferenceDIVWCoreArithmetic.equation view 12 lo_module_0_stmt_53687 Logic.eq_refl Logic.eq_refl.
 have ER:=ReferenceDIVWCoreArithmetic.equation view 13 lo_module_0_stmt_53688 Logic.eq_refl Logic.eq_refl.
 have EG:=ReferenceDIVWCoreArithmetic.equation view 14 lo_module_0_stmt_53689 Logic.eq_refl Logic.eq_refl.
 have[Left Right]:=ReferenceDIVWOperands.actual_inputs view.
 have LA:=ReferenceDIVWActualTypes.type32 view 50941%num ltac:(cbn[ReferenceDIVWActualTypes.targets32 List.In];tauto).
 have RB:=ReferenceDIVWActualTypes.type32 view 50940%num ltac:(cbn[ReferenceDIVWActualTypes.targets32 List.In];tauto).
 have LC:=ReferenceDIVWActualTypes.type32 view 50935%num ltac:(cbn[ReferenceDIVWActualTypes.targets32 List.In];tauto).
 have[CT CV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ EC Logic.eq_refl.
 change(TE.vtyp 50939%num(ActualFlatEdgeView.view_types view)=Fuint 32)in CT.
 change(Store.acc 50939%num(ActualRegisterLane.lane_store view)=ones 32)in CV.
 have LeftCompare:=compare32 50938%num 50941%num 50935%num _ _ LA LC(size_low 32 _)(NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.minimum_width)Left
 (ReferenceDIVWOverflowConstants.comparison_constant view)EL.
 have RightCompare:=compare32 50937%num 50940%num 50939%num _ _ RB CT(size_low 32 _)(size_ones 32)Right CV ER.
 have LT:=ReferenceDIVWActualTypes.type1 view 50938%num ltac:(cbn[ReferenceDIVWActualTypes.targets1 List.In];tauto).
 have RT:=ReferenceDIVWActualTypes.type1 view 50937%num ltac:(cbn[ReferenceDIVWActualTypes.targets1 List.In];tauto).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ EG Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref LeftCompare RightCompare in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 change(Store.acc 50936%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)
 (andB[::low 32(Store.acc 30773%num(ActualRegisterLane.lane_store view))==NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.min_word]
 [::low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view))==ones 32]))in Value.
 rewrite UIntForwardingFacts.fit_one_head UIntForwardingFacts.head_andB in Value.
 exact Value.
Qed.
Theorem actual_value:
 Store.acc 50926%num(ActualRegisterLane.lane_store view)=SignedWordQuotientAgreement.SignedWordQuotientAgreement.calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceDIVWActualSelection.actual_value view)
 /ReferenceDIVWActualSelection.calculate /ReferenceDIVWActualSelection.core
 actual_guard /SignedWordQuotientAgreement.SignedWordQuotientAgreement.calculate /SignedWordQuotientAgreement.SignedWordQuotientAgreement.core.
 case Zero:(low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view))==zeros 32);first reflexivity.
 case Guard:(exceptional_pair(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)));last reflexivity.
 move:Guard. rewrite /exceptional_pair. move/andP=>[/eqP Left /eqP Right].
 rewrite /ReferenceDIVWCoreArithmetic.calculate Left Right.
 have Special:low 32(sdivB NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.min_word(ones 32))=NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.min_word by vm_compute;reflexivity.
 by rewrite Special.
Qed.
End Actual.
Print Assumptions actual_guard.
Print Assumptions actual_value.
End ReferenceDIVWActualGuard.
Module ReferenceREMWActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_53930;lo_module_0_stmt_53931;lo_module_0_stmt_53932;lo_module_0_stmt_53933;lo_module_0_stmt_53934;lo_module_0_stmt_53935;lo_module_0_stmt_53936;lo_module_0_stmt_53937;lo_module_0_stmt_53938;lo_module_0_stmt_53939;lo_module_0_stmt_53940;lo_module_0_stmt_53941;lo_module_0_stmt_53942;lo_module_0_stmt_53943;lo_module_0_stmt_53944;lo_module_0_stmt_53945;lo_module_0_stmt_53946;lo_module_0_stmt_53947;lo_module_0_stmt_53948;lo_module_0_stmt_53949;lo_module_0_stmt_53951].
Definition positions : seq nat := [::53930;53931;53932;53933;53934;53935;53936;53937;53938;53939;53940;53941;53942;53943;53944;53945;53946;53947;53948;53949;53951].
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
End ReferenceREMWActualBindings.
Module ReferenceREMWCoreArithmetic.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceREMWActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceREMWActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceREMWActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceREMWActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceREMWActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceREMWActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.

Definition calculate left right:=low 32(sremB(low 32 left)(low 32 right)).
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 50674%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_53930 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_53931 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_53932 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_53933 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 5 lo_module_0_stmt_53935 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 6 lo_module_0_stmt_53936 Logic.eq_refl Logic.eq_refl.
 have E6:=equation view 7 lo_module_0_stmt_53937 Logic.eq_refl Logic.eq_refl.
 have E7:=equation view 8 lo_module_0_stmt_53938 Logic.eq_refl Logic.eq_refl.
 have LT:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RT:=RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 have[T6 V6]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E6 Logic.eq_refl.
 have[T7 V7]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E7 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0.
 change(Store.acc 50685%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30773%num(ActualRegisterLane.lane_store view)))in V0.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite RT in T2,V2.
 change(Store.acc 50684%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50550%num(ActualRegisterLane.lane_store view)))in V2.
 cbn[LoFirrtl.type_of_fexpr]in T1,T3.
 change(Store.acc 50672%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 50685%num(ActualRegisterLane.lane_store view))))in V1.
 change(Store.acc 50679%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 50684%num(ActualRegisterLane.lane_store view))))in V3.
 have LS:size(Store.acc 50672%num(ActualRegisterLane.lane_store view))=32 by rewrite V1 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have RS:size(Store.acc 50679%num(ActualRegisterLane.lane_store view))=32 by rewrite V3 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T1 in T4,V4.
 cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T3 in T5,V5.
 change(Store.acc 50683%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 32)(Store.acc 50672%num(ActualRegisterLane.lane_store view)))in V4.
 change(Store.acc 50682%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 32)(Store.acc 50679%num(ActualRegisterLane.lane_store view)))in V5.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ LS)in V4. rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ RS)in V5.
 rewrite LoExpressionFacts.value_binary in V6. cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T4 T5 in T6,V6.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V6.
 change(Store.acc 50681%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 32)(low 32(sremB(Store.acc 50683%num(ActualRegisterLane.lane_store view))(Store.acc 50682%num(ActualRegisterLane.lane_store view)))))in V6.
 have PS:size(low 32(sremB(Store.acc 50683%num(ActualRegisterLane.lane_store view))(Store.acc 50682%num(ActualRegisterLane.lane_store view))))=32 by rewrite size_low.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ PS)in V6.
 cbn[LoFirrtl.type_of_fexpr]in V7. rewrite T6 in V7.
 change(Store.acc 50674%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(Store.acc 50681%num(ActualRegisterLane.lane_store view)))in V7.
 rewrite V7 V6 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 32)) V4 V5 V1 V3 V0 V2 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite -!(@low_as_extract 32 _ Logic.eq_refl) !(low_low _ (Logic.eq_refl true:32<=64)) !low_low /calculate;reflexivity. all: reflexivity.
Qed.
Print Assumptions actual_value.
End ReferenceREMWCoreArithmetic.
Module ReferenceREMWActualTypes.

Definition frontier:seq(VarOrder.T*fgtyp):=[::(30773%num,Fuint 64);(50550%num,Fuint 64)].
Definition table:=TypeFlowCertificates.propagate_node_types ReferenceREMWActualBindings.statements(TypeFlowCertificates.frontier_type_table frontier).
Definition targets64:seq VarOrder.T:=[::50685%num;50684%num;50665%num;50666%num].
Definition targets1:seq VarOrder.T:=[::50673%num;50677%num;50676%num;50675%num;50670%num;50669%num].
Definition targets32:seq VarOrder.T:=[::50672%num;50679%num;50674%num;50680%num;50678%num;50671%num;50667%num;50668%num].
Lemma checked32:TypeFlowCertificates.check_type_targets targets32(Fuint 32)table=true.
Proof. vm_compute. reflexivity. Qed.
Lemma checked64:TypeFlowCertificates.check_type_targets targets64(Fuint 64)table=true.
Proof. vm_compute. reflexivity. Qed.
Lemma checked1:TypeFlowCertificates.check_type_targets targets1(Fuint 1)table=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque ReferenceREMWActualBindings.statements TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma frontier_types:List.Forall(fun kv=>TE.vtyp kv.1(ActualFlatEdgeView.view_types view)=kv.2)frontier.
Proof.
 unfold frontier. repeat(apply List.Forall_cons;[apply RFShift64.wide_type;cbn[RFShift64.sources List.In];tauto|]). constructor.
Qed.
Lemma actual_types:List.Forall(TypeFlowCertificates.type_node_equation(ActualFlatEdgeView.view_types view))ReferenceREMWActualBindings.statements.
Proof.
 apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)).
 apply List.Forall_forall. move=>st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceREMWActualBindings.source_nodes Member.
 have Pending:=ReferenceREMWActualBindings.pending st Member.
 destruct st;try discriminate Tag. exact(ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma type64 id:List.In id targets64 ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have Check:=checked64. unfold table in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier ReferenceREMWActualBindings.statements targets64(Fuint 64)(ActualFlatEdgeView.view_types view));[exact frontier_types|exact actual_types|exact Check|exact Member].
Qed.
Lemma type1 id:List.In id targets1 ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member. have Check:=checked1. unfold table in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier ReferenceREMWActualBindings.statements targets1(Fuint 1)(ActualFlatEdgeView.view_types view));[exact frontier_types|exact actual_types|exact Check|exact Member].
Qed.
Lemma type32 id:List.In id targets32 ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 32.
Proof.
 move=>Member. have Check:=checked32. unfold table in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier ReferenceREMWActualBindings.statements targets32(Fuint 32)(ActualFlatEdgeView.view_types view));[exact frontier_types|exact actual_types|exact Check|exact Member].
Qed.
End Actual.
Print Assumptions type32.
Print Assumptions type64.
Print Assumptions type1.
End ReferenceREMWActualTypes.
Module ReferenceREMWOperands.

Local Opaque TE.vtyp.
Theorem actual_inputs {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 50672%num(ActualRegisterLane.lane_store view)=low 32(Store.acc 30773%num(ActualRegisterLane.lane_store view)) /\
 Store.acc 50679%num(ActualRegisterLane.lane_store view)=low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=ReferenceREMWCoreArithmetic.equation view 0 lo_module_0_stmt_53930 Logic.eq_refl Logic.eq_refl.
 have E1:=ReferenceREMWCoreArithmetic.equation view 1 lo_module_0_stmt_53931 Logic.eq_refl Logic.eq_refl.
 have E2:=ReferenceREMWCoreArithmetic.equation view 2 lo_module_0_stmt_53932 Logic.eq_refl Logic.eq_refl.
 have E3:=ReferenceREMWCoreArithmetic.equation view 3 lo_module_0_stmt_53933 Logic.eq_refl Logic.eq_refl.
 have LT:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RT:=RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E3 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite RT in T2,V2.
 change(Store.acc 50685%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30773%num(ActualRegisterLane.lane_store view)))in V0.
 change(Store.acc 50684%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50550%num(ActualRegisterLane.lane_store view)))in V2.
 change(Store.acc 50672%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 50685%num(ActualRegisterLane.lane_store view))))in V1.
 change(Store.acc 50679%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 50684%num(ActualRegisterLane.lane_store view))))in V3.
 split;[rewrite V1 V0|rewrite V3 V2];
 rewrite(Word32SignExtensionCone.fit_extract 32 31 0 _ Logic.eq_refl) -(@low_as_extract 32 _ Logic.eq_refl) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low;
 exact(low_low _ (Logic.eq_refl true:32<=64)).
Qed.
Print Assumptions actual_inputs.
End ReferenceREMWOperands.
Module ReferenceREMWActualSelection.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Definition core left right guard:=if low 32 right==zeros 32 then low 32 left
 else if is_zero guard then ReferenceREMWCoreArithmetic.calculate left right else zeros 32.
Definition calculate left right guard:=NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(core left right guard).
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 50666%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view))(Store.acc 50675%num(ActualRegisterLane.lane_store view)).
Proof.
 have E8:=ReferenceREMWCoreArithmetic.equation view 9 lo_module_0_stmt_53939 Logic.eq_refl Logic.eq_refl.
 have E16:=ReferenceREMWCoreArithmetic.equation view 14 lo_module_0_stmt_53944 Logic.eq_refl Logic.eq_refl.
 have E17:=ReferenceREMWCoreArithmetic.equation view 15 lo_module_0_stmt_53945 Logic.eq_refl Logic.eq_refl.
 have E18:=ReferenceREMWCoreArithmetic.equation view 16 lo_module_0_stmt_53946 Logic.eq_refl Logic.eq_refl.
 have E19:=ReferenceREMWCoreArithmetic.equation view 17 lo_module_0_stmt_53947 Logic.eq_refl Logic.eq_refl.
 have E20:=ReferenceREMWCoreArithmetic.equation view 18 lo_module_0_stmt_53948 Logic.eq_refl Logic.eq_refl.
 have E21:=ReferenceREMWCoreArithmetic.equation view 19 lo_module_0_stmt_53949 Logic.eq_refl Logic.eq_refl.
 have E22:=ReferenceREMWCoreArithmetic.equation view 20 lo_module_0_stmt_53951 Logic.eq_refl Logic.eq_refl.
 have[Left Right]:=ReferenceREMWOperands.actual_inputs view.
 have AType:=ReferenceREMWActualTypes.type32 view 50672%num ltac:(cbn[ReferenceREMWActualTypes.targets32 List.In];tauto).
 have BType:=ReferenceREMWActualTypes.type32 view 50679%num ltac:(cbn[ReferenceREMWActualTypes.targets32 List.In];tauto).
 have CoreType:=ReferenceREMWActualTypes.type32 view 50674%num ltac:(cbn[ReferenceREMWActualTypes.targets32 List.In];tauto).
 have[T8 V8]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E8 Logic.eq_refl.
 have[T16 V16]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E16 Logic.eq_refl.
 have[T17 V17]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E17 Logic.eq_refl.
 rewrite value_binary in V8. cbn[LoFirrtl.type_of_fexpr]in V8. rewrite BType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V8.
 change(Store.acc 50673%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(Store.acc 50679%num(ActualRegisterLane.lane_store view))(zeros 32)))in V8.
 cbn[LoFirrtl.binop_bcmp]in V8. rewrite Right !size_low !size_zeros ?maxnn ?subnn ?zext0 in V8.
 change(Store.acc 50673%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view))==zeros 32])in V8.
 have FitBit:forall bit,LoCircuit.LoCircuit.fit(Fuint 1)[::bit]=[::bit]by move=>[];reflexivity.
 rewrite FitBit in V8.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V16. cbn[LoFirrtl.type_of_fexpr]in T16,V16. rewrite CoreType in T16,V16.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal !zext0 in V16.
 change(Store.acc 50671%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(if ~~is_zero(Store.acc 50675%num(ActualRegisterLane.lane_store view))then zeros 32 else Store.acc 50674%num(ActualRegisterLane.lane_store view)))in V16.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V17. cbn[LoFirrtl.type_of_fexpr]in T17,V17. rewrite AType T16 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !zext0 in T17,V17.
 change(Store.acc 50667%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(if ~~is_zero(Store.acc 50673%num(ActualRegisterLane.lane_store view))then Store.acc 50672%num(ActualRegisterLane.lane_store view)else Store.acc 50671%num(ActualRegisterLane.lane_store view)))in V17.
 have CoreWidth:size(Store.acc 50667%num(ActualRegisterLane.lane_store view))=32 by rewrite V17 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[ExtendedType ExtendedValue]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)50667%num 50670%num 50669%num 50668%num 50665%num T17 CoreWidth E18 E19 E20 E21.
 have[_ Final]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E22 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Final. rewrite ExtendedType in Final.
 change(Store.acc 50666%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50665%num(ActualRegisterLane.lane_store view)))in Final.
 rewrite Final ExtendedValue NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.low64 V17 V8 V16 Left(ReferenceREMWCoreArithmetic.actual_value view)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /calculate /core.
 case:(low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view))==zeros 32);cbn[is_zero];
 case:(is_zero(Store.acc 50675%num(ActualRegisterLane.lane_store view)));rewrite ?low_zeros /ReferenceREMWCoreArithmetic.calculate ?(low_low _ (leqnn 32));reflexivity.
Qed.
Print Assumptions actual_value.
End ReferenceREMWActualSelection.
Module ReferenceREMWOverflowGuard.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem active_guard_minus_one:
 is_zero(Store.acc 50675%num(ActualRegisterLane.lane_store view))=false ->
 low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view))=ones 32.
Proof.
 move=>Active.
 have EL:=ReferenceREMWCoreArithmetic.equation view 10 lo_module_0_stmt_53940 Logic.eq_refl Logic.eq_refl.
 have EC:=ReferenceREMWCoreArithmetic.equation view 11 lo_module_0_stmt_53941 Logic.eq_refl Logic.eq_refl.
 have EE:=ReferenceREMWCoreArithmetic.equation view 12 lo_module_0_stmt_53942 Logic.eq_refl Logic.eq_refl.
 have EG:=ReferenceREMWCoreArithmetic.equation view 13 lo_module_0_stmt_53943 Logic.eq_refl Logic.eq_refl.
 have[LT _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ EL Logic.eq_refl.
 change(TE.vtyp 50677%num(ActualFlatEdgeView.view_types view)=Fuint 1)in LT.
 have RT:=ReferenceREMWActualTypes.type1 view 50676%num ltac:(cbn[ReferenceREMWActualTypes.targets1 List.In];tauto).
 have[_ Guard]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ EG Logic.eq_refl.
 rewrite value_binary in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard.
 rewrite LT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Guard.
 cbn[LoFirrtl.ebinop_op]in Guard. rewrite !zext0 in Guard.
 change(Store.acc 50675%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc 50677%num(ActualRegisterLane.lane_store view))(Store.acc 50676%num(ActualRegisterLane.lane_store view))))in Guard.
 rewrite UIntForwardingFacts.fit_one_head UIntForwardingFacts.head_andB in Guard.
 have Conjunction:(head false(Store.acc 50677%num(ActualRegisterLane.lane_store view)) &&head false(Store.acc 50676%num(ActualRegisterLane.lane_store view)))=true.
 { rewrite Guard in Active. case C:(head false(Store.acc 50677%num(ActualRegisterLane.lane_store view)) &&head false(Store.acc 50676%num(ActualRegisterLane.lane_store view)));first reflexivity.
   rewrite C in Active. discriminate Active. }
 have/andP[_ RightOn]:=Conjunction.
 have[CT CV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ EC Logic.eq_refl.
 change(Store.acc 50678%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(ones 32))in CV.
 have Constant:Store.acc 50678%num(ActualRegisterLane.lane_store view)=ones 32.
 { rewrite CV. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_ones 32). }
 have AT:=ReferenceREMWActualTypes.type32 view 50679%num ltac:(cbn[ReferenceREMWActualTypes.targets32 List.In];tauto).
 have[_ AV]:=ReferenceREMWOperands.actual_inputs view.
 have[_ Compare]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ EE Logic.eq_refl.
 rewrite value_binary in Compare. cbn[LoFirrtl.type_of_fexpr]in Compare.
 have CTyp:=ReferenceREMWActualTypes.type32 view 50678%num ltac:(cbn[ReferenceREMWActualTypes.targets32 List.In];tauto).
 rewrite AT CTyp !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Constant AV in Compare.
 change(Store.acc 50676%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view)))(ones 32)))in Compare.
 cbn[LoFirrtl.binop_bcmp]in Compare. rewrite !size_low !size_ones ?maxnn ?subnn ?zext0 in Compare.
 change(Store.acc 50676%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view))==ones 32])in Compare.
 rewrite UIntForwardingFacts.fit_one_head in Compare.
 rewrite Compare in RightOn. cbn in RightOn. apply/eqP. exact RightOn.
Qed.
Theorem actual_value:
 Store.acc 50666%num(ActualRegisterLane.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(ReferenceREMWCoreArithmetic.calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view))).
Proof.
 rewrite(ReferenceREMWActualSelection.actual_value view)/ReferenceREMWActualSelection.calculate /ReferenceREMWActualSelection.core.
 case Zero:(low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view))==zeros 32).
 - have Word:low 32(Store.acc 50550%num(ActualRegisterLane.lane_store view))=zeros 32 by apply/eqP;exact Zero.
   rewrite /ReferenceREMWCoreArithmetic.calculate Word SignedWordRemainderZeroCases.SignedWordRemainderZeroCases.divisor_zero.
   by rewrite (low_low _ (leqnn 32)).
 - case Guard:(is_zero(Store.acc 50675%num(ActualRegisterLane.lane_store view)));first reflexivity.
   have Minus:=active_guard_minus_one Guard.
   rewrite /ReferenceREMWCoreArithmetic.calculate Minus(SignedWordRemainderZeroCases.SignedWordRemainderZeroCases.divisor_minus_one _ (size_low 32 _)).
   by rewrite low_zeros.
Qed.
End Actual.
Print Assumptions active_guard_minus_one.
Print Assumptions actual_value.
End ReferenceREMWOverflowGuard.
Module SignedWordRemainderAgreement.

Theorem widened_remainder left right:
 sremB(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate left)(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate right)=sext 32(sremB(low 32 left)(low 32 right)).
Proof.
 have SmallSize:size(sremB(low 32 left)(low 32 right))=32 by rewrite size_sremB size_low.
 have Small:=@to_Z_sremB_full(low 32 left)(low 32 right)ltac:(by rewrite size_low)ltac:(by rewrite !size_low).
 have Wide:=@to_Z_sremB_full(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate left)(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate right)ltac:(by rewrite NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.width)ltac:(by rewrite !NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.width).
 apply to_Z_inj_ss;first by rewrite size_sremB NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.width size_sext SmallSize.
 rewrite to_Z_sext Wide Small /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !to_Z_sext. reflexivity.
Qed.
Theorem actual_word_remainder left right:
 NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(sremB(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate left)(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate right))=NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(ReferenceREMWCoreArithmetic.calculate left right).
Proof.
 have SmallSize:size(sremB(low 32 left)(low 32 right))=32 by rewrite size_sremB size_low.
 have Low:low 32(sremB(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate left)(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate right))=sremB(low 32 left)(low 32 right).
 { rewrite widened_remainder /sext. exact(@low_size_cat 32 _ _ SmallSize). }
 rewrite /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate Low /ReferenceREMWCoreArithmetic.calculate(low_low _ (leqnn 32)).
 have Keep:low 32(sremB(low 32 left)(low 32 right))=sremB(low 32 left)(low 32 right)by rewrite -{1}SmallSize low_size.
 by rewrite Keep.
Qed.
Print Assumptions widened_remainder.
Print Assumptions actual_word_remainder.
End SignedWordRemainderAgreement.
