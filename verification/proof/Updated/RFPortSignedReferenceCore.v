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
Module ReferenceDIVActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_53061;lo_module_0_stmt_53062;lo_module_0_stmt_53063;lo_module_0_stmt_53064;lo_module_0_stmt_53065;lo_module_0_stmt_53066].
Definition positions : seq nat := [::53061;53062;53063;53064;53065;53066].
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
End ReferenceDIVActualBindings.

Module ReferenceDIVCoreArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceDIVActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceDIVActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceDIVActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceDIVActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceDIVActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceDIVActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.


Definition calculate left right:=low 64(sdivB(low 64 left)(low 64 right)).
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 51563%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_53061 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_53062 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_53063 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_53064 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_53065 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 5 lo_module_0_stmt_53066 Logic.eq_refl Logic.eq_refl.
 have LT:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RT:=RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0.
 change(Store.acc 51576%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30773%num(ActualRegisterLane.lane_store view)))in V0.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite T0 in T1,V1.
 change(Store.acc 51574%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 51576%num(ActualRegisterLane.lane_store view)))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite RT in T2,V2.
 change(Store.acc 51575%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50550%num(ActualRegisterLane.lane_store view)))in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3. rewrite T2 in T3,V3.
 change(Store.acc 51573%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 51575%num(ActualRegisterLane.lane_store view)))in V3.
 have LS:size(Store.acc 51576%num(ActualRegisterLane.lane_store view))=64 by rewrite V0 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have RS:size(Store.acc 51575%num(ActualRegisterLane.lane_store view))=64 by rewrite V2 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ LS)in V1. rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ RS)in V3.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T1 T3 in T4,V4.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V4.
 change(Store.acc 51572%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(sext 1(sdivB(Store.acc 51574%num(ActualRegisterLane.lane_store view))(Store.acc 51573%num(ActualRegisterLane.lane_store view)))))in V4.
 have PS:size(sext 1(sdivB(Store.acc 51574%num(ActualRegisterLane.lane_store view))(Store.acc 51573%num(ActualRegisterLane.lane_store view))))=65 by rewrite size_sext size_sdivB V1 LS.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ PS)in V4.
 cbn[LoFirrtl.type_of_fexpr]in V5.
 change(Store.acc 51563%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 51572%num(ActualRegisterLane.lane_store view))))in V5.
 rewrite -(@low_as_extract 64 _ Logic.eq_refl)in V5.
 rewrite V5 V4 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 64)) V1 V3 V0 V2 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 have SW:size(sdivB(low 64(Store.acc 30773%num(ActualRegisterLane.lane_store view)))(low 64(Store.acc 50550%num(ActualRegisterLane.lane_store view))))=64 by rewrite size_sdivB size_low.
 have Keep:=low_size(sdivB(low 64(Store.acc 30773%num(ActualRegisterLane.lane_store view)))(low 64(Store.acc 50550%num(ActualRegisterLane.lane_store view)))).
 rewrite SW in Keep.
 by rewrite /calculate /sext (@low_size_cat 64 _ _ SW) Keep.
Qed.
Print Assumptions actual_value.
End ReferenceDIVCoreArithmetic.

Module ReferenceREMActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_53308;lo_module_0_stmt_53309;lo_module_0_stmt_53310;lo_module_0_stmt_53311;lo_module_0_stmt_53312;lo_module_0_stmt_53313].
Definition positions : seq nat := [::53308;53309;53310;53311;53312;53313].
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
End ReferenceREMActualBindings.

Module ReferenceREMCoreArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceREMActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceREMActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceREMActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceREMActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceREMActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceREMActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.


Definition calculate left right:=low 64(sremB(low 64 left)(low 64 right)).
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 51310%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_53308 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_53309 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_53310 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_53311 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_53312 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 5 lo_module_0_stmt_53313 Logic.eq_refl Logic.eq_refl.
 have LT:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RT:=RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0.
 change(Store.acc 51323%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30773%num(ActualRegisterLane.lane_store view)))in V0.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite T0 in T1,V1.
 change(Store.acc 51321%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 51323%num(ActualRegisterLane.lane_store view)))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite RT in T2,V2.
 change(Store.acc 51322%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50550%num(ActualRegisterLane.lane_store view)))in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3. rewrite T2 in T3,V3.
 change(Store.acc 51320%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 51322%num(ActualRegisterLane.lane_store view)))in V3.
 have LS:size(Store.acc 51323%num(ActualRegisterLane.lane_store view))=64 by rewrite V0 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have RS:size(Store.acc 51322%num(ActualRegisterLane.lane_store view))=64 by rewrite V2 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ LS)in V1. rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ RS)in V3.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T1 T3 in T4,V4.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V4.
 change(Store.acc 51319%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(low 64(sremB(Store.acc 51321%num(ActualRegisterLane.lane_store view))(Store.acc 51320%num(ActualRegisterLane.lane_store view)))))in V4.
 have PS:size(low 64(sremB(Store.acc 51321%num(ActualRegisterLane.lane_store view))(Store.acc 51320%num(ActualRegisterLane.lane_store view))))=64 by rewrite size_low.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ PS)in V4.
 cbn[LoFirrtl.type_of_fexpr]in V5. rewrite T4 in V5.
 change(Store.acc 51310%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 51319%num(ActualRegisterLane.lane_store view)))in V5.
 rewrite V5 V4 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 64)) V1 V3 V0 V2 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 reflexivity.
Qed.
Print Assumptions actual_value.
End ReferenceREMCoreArithmetic.
