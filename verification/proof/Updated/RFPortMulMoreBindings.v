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
From NutUpdated Require Import RFPortDivUnsignedWord RFPortMulOperands.
From NutProof Require MULW64Arithmetic MULHighArithmetic.
Module ReferenceMULHActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_52707;lo_module_0_stmt_52708;lo_module_0_stmt_52709;lo_module_0_stmt_52710;lo_module_0_stmt_52711;lo_module_0_stmt_52712;lo_module_0_stmt_52713;lo_module_0_stmt_52715].
Definition positions : seq nat := [::52707;52708;52709;52710;52711;52712;52713;52715].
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
End ReferenceMULHActualBindings.
Module ReferenceMULHActualArithmetic.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceMULHActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceMULHActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceMULHActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceMULHActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceMULHActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceMULHActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.

Definition calculate:=MULHighArithmetic.MULHighArithmetic.signed64.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 51932%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_52707 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_52708 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_52709 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_52710 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_52711 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 5 lo_module_0_stmt_52712 Logic.eq_refl Logic.eq_refl.
 have E6:=equation view 6 lo_module_0_stmt_52713 Logic.eq_refl Logic.eq_refl.
 have E7:=equation view 7 lo_module_0_stmt_52715 Logic.eq_refl Logic.eq_refl.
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
 change(Store.acc 51938%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30773%num(ActualRegisterLane.lane_store view)))in V0.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite T0 in T1,V1.
 change(Store.acc 51936%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 51938%num(ActualRegisterLane.lane_store view)))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite RT in T2,V2.
 change(Store.acc 51937%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50550%num(ActualRegisterLane.lane_store view)))in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3. rewrite T2 in T3,V3.
 change(Store.acc 51935%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 51937%num(ActualRegisterLane.lane_store view)))in V3.
 have LS:size(Store.acc 51938%num(ActualRegisterLane.lane_store view))=64 by rewrite V0 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have RS:size(Store.acc 51937%num(ActualRegisterLane.lane_store view))=64 by rewrite V2 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ LS)in V1. rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ RS)in V3.
 have CLS:size(Store.acc 51936%num(ActualRegisterLane.lane_store view))=64 by rewrite V1 LS.
 have CRS:size(Store.acc 51935%num(ActualRegisterLane.lane_store view))=64 by rewrite V3 RS.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T1 T3 in T4,V4.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V4.
 change(Store.acc 51934%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 128)(LoFirrtl.Sfull_mul(Store.acc 51936%num(ActualRegisterLane.lane_store view))(Store.acc 51935%num(ActualRegisterLane.lane_store view))))in V4.
 have PS:size(LoFirrtl.Sfull_mul(Store.acc 51936%num(ActualRegisterLane.lane_store view))(Store.acc 51935%num(ActualRegisterLane.lane_store view))) = 128 by rewrite LoFirrtl.size_Sfull_mul CLS CRS.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ PS)in V4.
 cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T4 in T5,V5.
 change(Store.acc 51933%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 128)(Store.acc 51934%num(ActualRegisterLane.lane_store view)))in V5.
 cbn[LoFirrtl.type_of_fexpr]in T6.
 change(Store.acc 51931%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 127 64(Store.acc 51933%num(ActualRegisterLane.lane_store view))))in V6.
 cbn[LoFirrtl.type_of_fexpr]in V7. rewrite T6 in V7.
 change(Store.acc 51932%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 51931%num(ActualRegisterLane.lane_store view)))in V7.
 rewrite V7 V6 V5 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (Logic.eq_refl true:64<=64))
 (RFMultiply.extract_low 127 64 128 _ Logic.eq_refl).
 have ExtractFit:forall word,low 64(extract 127 64 word)=extract 127 64 word.
 { move=>word. have EWSize:size(extract 127 64 word)=64 by rewrite size_extract.
   rewrite -{1}EWSize. exact(low_size _). }
 rewrite ExtractFit.
 rewrite V4 V1 V3 V0 V2 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. reflexivity.
Qed.
Print Assumptions actual_value.
End ReferenceMULHActualArithmetic.
Module ReferenceMULHSUActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_52825;lo_module_0_stmt_52826;lo_module_0_stmt_52827;lo_module_0_stmt_52828;lo_module_0_stmt_52829;lo_module_0_stmt_52830;lo_module_0_stmt_52831;lo_module_0_stmt_52832;lo_module_0_stmt_52833;lo_module_0_stmt_52835].
Definition positions : seq nat := [::52825;52826;52827;52828;52829;52830;52831;52832;52833;52835].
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
End ReferenceMULHSUActualBindings.
Module ReferenceMULHSUActualArithmetic.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceMULHSUActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceMULHSUActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceMULHSUActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceMULHSUActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceMULHSUActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceMULHSUActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.

Definition calculate left right:=extract 127 64(LoFirrtl.Sfull_mul(low 64 left)(zext 1(low 64 right))).
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 51809%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_52825 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_52826 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_52827 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_52828 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_52829 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 5 lo_module_0_stmt_52830 Logic.eq_refl Logic.eq_refl.
 have E6:=equation view 6 lo_module_0_stmt_52831 Logic.eq_refl Logic.eq_refl.
 have E7:=equation view 7 lo_module_0_stmt_52832 Logic.eq_refl Logic.eq_refl.
 have E8:=equation view 8 lo_module_0_stmt_52833 Logic.eq_refl Logic.eq_refl.
 have E9:=equation view 9 lo_module_0_stmt_52835 Logic.eq_refl Logic.eq_refl.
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
 have[T8 V8]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E8 Logic.eq_refl.
 have[T9 V9]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E9 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0.
 change(Store.acc 51817%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30773%num(ActualRegisterLane.lane_store view)))in V0.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite T0 in T1,V1.
 change(Store.acc 51815%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 51817%num(ActualRegisterLane.lane_store view)))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite RT in T2,V2.
 change(Store.acc 51816%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50550%num(ActualRegisterLane.lane_store view)))in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3. rewrite T2 in T3,V3.
 change(Store.acc 51814%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(LoFirrtl.eunop_op Ucvt(TE.vtyp 51816%num(ActualFlatEdgeView.view_types view))(Store.acc 51816%num(ActualRegisterLane.lane_store view))))in V3.
 rewrite T2 in V3.
 change(Store.acc 51814%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(zext 1(Store.acc 51816%num(ActualRegisterLane.lane_store view))))in V3.
 have LS:size(Store.acc 51817%num(ActualRegisterLane.lane_store view))= 64 by rewrite V0 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have RS:size(Store.acc 51816%num(ActualRegisterLane.lane_store view))= 64 by rewrite V2 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have RZ:size(zext 1(Store.acc 51816%num(ActualRegisterLane.lane_store view)))= 65 by rewrite size_zext RS.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ LS)in V1. rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ RZ)in V3.
 have CLS:size(Store.acc 51815%num(ActualRegisterLane.lane_store view))= 64 by rewrite V1 LS.
 have CRS:size(Store.acc 51814%num(ActualRegisterLane.lane_store view))= 65 by rewrite V3 RZ.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T1 T3 in T4,V4.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V4.
 change(Store.acc 51813%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 129)(LoFirrtl.Sfull_mul(Store.acc 51815%num(ActualRegisterLane.lane_store view))(Store.acc 51814%num(ActualRegisterLane.lane_store view))))in V4.
 have PS:size(LoFirrtl.Sfull_mul(Store.acc 51815%num(ActualRegisterLane.lane_store view))(Store.acc 51814%num(ActualRegisterLane.lane_store view))) = 129 by rewrite LoFirrtl.size_Sfull_mul CLS CRS.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ PS)in V4.
 have ProductWidth:size(Store.acc 51813%num(ActualRegisterLane.lane_store view))= 129 by rewrite V4 PS.
 cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T4 in T5,V5.
 change(Store.acc 51812%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 128)(low(size(Store.acc 51813%num(ActualRegisterLane.lane_store view))-1)(Store.acc 51813%num(ActualRegisterLane.lane_store view))))in V5.
 rewrite ProductWidth in V5.
 have TailWidth:size(Store.acc 51812%num(ActualRegisterLane.lane_store view))= 128 by rewrite V5 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T5 in T6,V6.
 change(Store.acc 51811%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 128)(Store.acc 51812%num(ActualRegisterLane.lane_store view)))in V6.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ TailWidth)in V6.
 cbn[LoFirrtl.type_of_fexpr]in T7,V7. rewrite T6 in T7,V7.
 change(Store.acc 51810%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 128)(Store.acc 51811%num(ActualRegisterLane.lane_store view)))in V7.
 cbn[LoFirrtl.type_of_fexpr]in T8.
 change(Store.acc 51808%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 127 64(Store.acc 51810%num(ActualRegisterLane.lane_store view))))in V8.
 cbn[LoFirrtl.type_of_fexpr]in V9. rewrite T8 in V9.
 change(Store.acc 51809%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 51808%num(ActualRegisterLane.lane_store view)))in V9.
 have ExtractFit:forall word,low 64(extract 127 64 word)=extract 127 64 word.
 { move=>word. have Width:size(extract 127 64 word)= 64 by rewrite size_extract.
   rewrite -{1}Width. exact(low_size _). }
 rewrite V9 V8 V7 V6 V5 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))
 !(RFMultiply.extract_low 127 64 128 _ Logic.eq_refl) ExtractFit.
 rewrite V4 V1 V3 V0 V2 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. reflexivity.
Qed.
Print Assumptions actual_value.
End ReferenceMULHSUActualArithmetic.
Module ReferenceMULWActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_53554;lo_module_0_stmt_53555;lo_module_0_stmt_53556;lo_module_0_stmt_53557;lo_module_0_stmt_53558;lo_module_0_stmt_53559;lo_module_0_stmt_53560;lo_module_0_stmt_53561;lo_module_0_stmt_53562;lo_module_0_stmt_53563;lo_module_0_stmt_53565].
Definition positions : seq nat := [::53554;53555;53556;53557;53558;53559;53560;53561;53562;53563;53565].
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
End ReferenceMULWActualBindings.
Module ReferenceMULWActualArithmetic.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceMULWActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceMULWActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceMULWActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceMULWActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceMULWActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceMULWActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.
Definition calculate:=MULW64Arithmetic.MULW64Arithmetic.calculate.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 51061%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_53554 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_53555 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_53556 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_53557 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_53558 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 5 lo_module_0_stmt_53559 Logic.eq_refl Logic.eq_refl.
 have E6:=equation view 6 lo_module_0_stmt_53560 Logic.eq_refl Logic.eq_refl.
 have E7:=equation view 7 lo_module_0_stmt_53561 Logic.eq_refl Logic.eq_refl.
 have E8:=equation view 8 lo_module_0_stmt_53562 Logic.eq_refl Logic.eq_refl.
 have E9:=equation view 9 lo_module_0_stmt_53563 Logic.eq_refl Logic.eq_refl.
 have E10:=equation view 10 lo_module_0_stmt_53565 Logic.eq_refl Logic.eq_refl.
 have LT:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RT:=RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T10 V10]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E10 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0.
 change(Store.acc 51070%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30773%num(ActualRegisterLane.lane_store view)))in V0.
 cbn[LoFirrtl.type_of_fexpr]in T1.
 change(Store.acc 51068%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 51070%num(ActualRegisterLane.lane_store view))))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite RT in T2,V2.
 change(Store.acc 51069%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50550%num(ActualRegisterLane.lane_store view)))in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3.
 change(Store.acc 51067%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 51069%num(ActualRegisterLane.lane_store view))))in V3.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T1 T3 in T4,V4.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V4.
 change(Store.acc 51066%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(full_mul(Store.acc 51068%num(ActualRegisterLane.lane_store view))(Store.acc 51067%num(ActualRegisterLane.lane_store view))))in V4.
 have[T9 V9]:=Word32SignExtensionCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)51066%num 51062%num 51065%num 51064%num 51063%num 51060%num T4 E5 E6 E7 E8 E9.
 cbn[LoFirrtl.type_of_fexpr]in V10. rewrite T9 in V10.
 change(Store.acc 51061%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 51060%num(ActualRegisterLane.lane_store view)))in V10.
 rewrite V10 V9 dut_fit_uint_low Word32SignExtensionFacts.Word32SignExtensionFacts.low64.
 rewrite /calculate MULW64Arithmetic.MULW64Arithmetic.reference32 /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate V4 V1 V3 V0 V2 !dut_fit_uint_low.
 rewrite -!(@low_as_extract 32 _ Logic.eq_refl) !(low_low _ (Logic.eq_refl true:32<=64)) !low_low;reflexivity.
Qed.
Print Assumptions actual_value.
End ReferenceMULWActualArithmetic.
Module DUTMULWControlFacts.

Definition frontier:=[::(76033%num,(Fuint 7,from_nat 7 8))].
Definition fields:seq(VarOrder.T*bool):=[::(79585%num,false);(79630%num,true);(79643%num,true)].
Lemma certificate:all(fun field=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target field.1(Fuint 1)[::field.2]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow frontier DUTMULResultFacts.control_nodes))fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque UpdatedNutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Theorem control_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states)identifier bit:
 Store.acc 76033%num(ActualRegisterLane.lane_store view)=from_nat 7 8 ->
 List.In(identifier,bit)fields -> Store.acc identifier(ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=>Function Member.
 have Frontiers:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)frontier.
 { constructor;last constructor. split;last exact Function.
   apply(DUTMULResultFacts.type7 view). cbn[DUTMULResultBindings.targets7 List.In];tauto. }
 have Equations:=DUTMULResultFacts.actual_nodes view DUTMULResultFacts.control_nodes DUTMULResultFacts.control_tags DUTMULResultFacts.control_included.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ certificate Member.
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)Frontiers Equations Check)).
Qed.
End DUTMULWControlFacts.
Module DUTMULWInputLookup.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member:=cbn[DUTMULInputLookupBindings.statements List.In];tauto.
Ltac wide:=apply DUTMULInputLookupFacts.type65;cbn[DUTMULInputLookupBindings.targets65 List.In];tauto.
Definition frontier:=[::(76033%num,(Fuint 7,from_nat 7 8))].
Definition fields:=DUTMULInputLookupFacts.control_fields DUTMULInputLookupFacts.MulOp.
Lemma certificate:all(fun field=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target field.1(Fuint 1)[::field.2]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow frontier DUTMULInputLookupFacts.control_nodes))fields=true.
Proof. vm_compute. reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem control_value identifier bit:
 Store.acc 76033%num(ActualRegisterLane.lane_store view)=from_nat 7 8 ->
 List.In(identifier,bit)fields -> Store.acc identifier(ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=>Function Member.
 have Frontiers:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)frontier.
 { constructor;last constructor. split;last exact Function.
   apply(DUTMULInputLookupFacts.type7 view). cbn[DUTMULInputLookupBindings.targets7 List.In];tauto. }
 have Equations:=DUTMULInputLookupFacts.actual_nodes view DUTMULInputLookupFacts.control_nodes DUTMULInputLookupFacts.control_tags DUTMULInputLookupFacts.control_included.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ certificate Member.
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)Frontiers Equations Check)).
Qed.
Theorem actual_inputs :
 Store.acc 76033%num(ActualRegisterLane.lane_store view)=from_nat 7 8 ->
 low 64(Store.acc 79603%num(ActualRegisterLane.lane_store view))=low 64(Store.acc 76035%num(ActualRegisterLane.lane_store view)) /\
 low 64(Store.acc 79601%num(ActualRegisterLane.lane_store view))=low 64(Store.acc 76034%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have C44489:=control_value 79692%num true Function ltac:(cbn[fields DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44481:=DUTMULInputLookup.mux_literal view 79684%num 79692%num 79691%num true ltac:(wide) C44489 ltac:(member).
 have C44487:=control_value 79690%num false Function ltac:(cbn[fields DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44480:=DUTMULInputLookup.mux_literal view 79683%num 79690%num 79689%num false ltac:(wide) C44487 ltac:(member).
 have C44485:=control_value 79688%num false Function ltac:(cbn[fields DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44478:=DUTMULInputLookup.mux_literal view 79681%num 79688%num 79687%num false ltac:(wide) C44485 ltac:(member).
 have C44483:=control_value 79686%num false Function ltac:(cbn[fields DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44476:=DUTMULInputLookup.mux_literal view 79679%num 79686%num 79685%num false ltac:(wide) C44483 ltac:(member).
 have O44479:=DUTMULInputLookup.or_value view 79682%num 79684%num 79683%num ltac:(wide) ltac:(wide) ltac:(member).
 have O44477:=DUTMULInputLookup.or_value view 79680%num 79682%num 79681%num ltac:(wide) ltac:(wide) ltac:(member).
 have O44411:=DUTMULInputLookup.or_value view 79614%num 79680%num 79679%num ltac:(wide) ltac:(wide) ltac:(member).
 have Alias44399:=DUTMULInputLookup.reference view 79602%num 79614%num ltac:(wide) ltac:(member).
 have PT44400:=DUTMULInputLookupTypes.field_type view 79603%num(Fuint 65) ltac:(cbn[DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have Port44400:=ActualRegisterLane.lane_reference_connection view 79603%num 79602%num 65 ltac:(apply DUTMULInputLookupBindings.pending;member) PT44400.
 have ST41549:=DUTMULInputLookupTypes.field_type view 76035%num(Fuint 64) ltac:(cbn[DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have Cat41549:=DUTMULInputLookup.cat_zero view 79691%num 76035%num ST41549 ltac:(member).
 have Result41549:low 64(Store.acc 79603%num(ActualRegisterLane.lane_store view))=low 64(zext 1(Store.acc 76035%num(ActualRegisterLane.lane_store view))).
 { rewrite Port44400 Alias44399 O44411 O44477 O44479 M44481 M44480 M44478 M44476 !DUTMULInputLookup.or_zero_fit !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Cat41549 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !low_low;reflexivity. }
 have C44473:=control_value 79676%num true Function ltac:(cbn[fields DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44465:=DUTMULInputLookup.mux_literal view 79668%num 79676%num 79675%num true ltac:(wide) C44473 ltac:(member).
 have C44471:=control_value 79674%num false Function ltac:(cbn[fields DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44464:=DUTMULInputLookup.mux_literal view 79667%num 79674%num 79673%num false ltac:(wide) C44471 ltac:(member).
 have C44469:=control_value 79672%num false Function ltac:(cbn[fields DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44462:=DUTMULInputLookup.mux_literal view 79665%num 79672%num 79671%num false ltac:(wide) C44469 ltac:(member).
 have C44467:=control_value 79670%num false Function ltac:(cbn[fields DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44460:=DUTMULInputLookup.mux_literal view 79663%num 79670%num 79669%num false ltac:(wide) C44467 ltac:(member).
 have O44463:=DUTMULInputLookup.or_value view 79666%num 79668%num 79667%num ltac:(wide) ltac:(wide) ltac:(member).
 have O44461:=DUTMULInputLookup.or_value view 79664%num 79666%num 79665%num ltac:(wide) ltac:(wide) ltac:(member).
 have O44410:=DUTMULInputLookup.or_value view 79613%num 79664%num 79663%num ltac:(wide) ltac:(wide) ltac:(member).
 have Alias44397:=DUTMULInputLookup.reference view 79600%num 79613%num ltac:(wide) ltac:(member).
 have PT44398:=DUTMULInputLookupTypes.field_type view 79601%num(Fuint 65) ltac:(cbn[DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have Port44398:=ActualRegisterLane.lane_reference_connection view 79601%num 79600%num 65 ltac:(apply DUTMULInputLookupBindings.pending;member) PT44398.
 have ST41548:=DUTMULInputLookupTypes.field_type view 76034%num(Fuint 64) ltac:(cbn[DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have Cat41548:=DUTMULInputLookup.cat_zero view 79675%num 76034%num ST41548 ltac:(member).
 have Result41548:low 64(Store.acc 79601%num(ActualRegisterLane.lane_store view))=low 64(zext 1(Store.acc 76034%num(ActualRegisterLane.lane_store view))).
 { rewrite Port44398 Alias44397 O44410 O44461 O44463 M44465 M44464 M44462 M44460 !DUTMULInputLookup.or_zero_fit !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Cat41548 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !low_low;reflexivity. }
 split.
 - rewrite Result41549. apply to_Zpos_inj_ss;first by rewrite !size_low.
   rewrite -!(@to_Zpos_mod_pow2 _ 64) to_Zpos_zext;reflexivity.
 - rewrite Result41548. apply to_Zpos_inj_ss;first by rewrite !size_low.
   rewrite -!(@to_Zpos_mod_pow2 _ 64) to_Zpos_zext;reflexivity.
Qed.
End Actual.
End DUTMULWInputLookup.
Module DUTMULWResult.

Local Opaque TE.vtyp LoCircuit.LoCircuit.fit LoCircuit.LoCircuit.pending UpdatedNutCoreModel.lo_module_0_stmts.
Ltac member:=apply DUTMULResultBindings.pending;cbn[DUTMULResultBindings.statements List.In];tauto.
Ltac wide:=apply DUTMULResultFacts.type64;cbn[DUTMULResultBindings.targets64 List.In];tauto.
Theorem actual_result {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76033%num(ActualRegisterLane.lane_store view)=from_nat 7 8 ->
 Store.acc 76379%num(ActualRegisterLane.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 79644%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have CD:=DUTMULWControlFacts.control_value view 79585%num false Function ltac:(cbn[DUTMULWControlFacts.fields List.In];tauto).
 have CW:=DUTMULWControlFacts.control_value view 79630%num true Function ltac:(cbn[DUTMULWControlFacts.fields List.In];tauto).
 have CM:=DUTMULWControlFacts.control_value view 79643%num true Function ltac:(cbn[DUTMULWControlFacts.fields List.In];tauto).
 have ED:=DUTMULResult.mux64 view 79628%num 79585%num 79636%num 79635%num false ltac:(cbn[DUTMULResultBindings.statements List.In];tauto)ltac:(wide)ltac:(wide)CD.
 have EM:=DUTMULResult.mux64 view 79635%num 79643%num 79642%num 79641%num true ltac:(cbn[DUTMULResultBindings.statements List.In];tauto)ltac:(wide)ltac:(wide)CM.
 have[_ Low]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 79642%num _(ActualFlatEdgeView.view_nodes view 79642%num(@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T 79644%num))ltac:(member))Logic.eq_refl.
 change(Store.acc 79642%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 79644%num(ActualRegisterLane.lane_store view))))in Low.
 rewrite(MDUWordResult.selected_word view CW) ED EM Low /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -(@low_as_extract 64 _ Logic.eq_refl).
 rewrite !(low_low _ (Logic.eq_refl true:32<=64)). reflexivity.
Qed.
End DUTMULWResult.
Module MULHighModeArithmetic.

Definition left op word:=match op with DUTMULHighResultFacts.UnsignedUnsigned=>zext 1 word|_=>sext 1 word end.
Definition right op word:=match op with DUTMULHighResultFacts.SignedSigned=>sext 1 word|_=>zext 1 word end.
Definition calculate op l r:=match op with
 |DUTMULHighResultFacts.SignedSigned=>NutProof.MULHighArithmetic.MULHighArithmetic.signed64 l r
 |DUTMULHighResultFacts.SignedUnsigned=>extract 127 64(LoFirrtl.Sfull_mul(low 64 l)(zext 1(low 64 r)))
 |DUTMULHighResultFacts.UnsignedUnsigned=>extract 127 64(full_mul(low 64 l)(low 64 r)) end.
Lemma encoded_high op l r:
 size l=64 ->size r=64 ->
 extract 127 64(LoFirrtl.Sfull_mul(left op l)(right op r))=calculate op l r.
Proof.
 move=>LS RS.
 have LL:low 64 l=l by rewrite -{1}LS;exact(low_size _).
 have RR:low 64 r=r by rewrite -{1}RS;exact(low_size _).
 destruct op;rewrite /left /right /calculate /NutProof.MULHighArithmetic.MULHighArithmetic.signed64 LL RR.
 - have Eq:=f_equal(extract 127 64)(NutProof.MULHighArithmetic.MULHighArithmetic.sign_extended_product l r LS RS).
   rewrite(RFMultiply.extract_low 127 64 128 _ Logic.eq_refl)in Eq. exact Eq.
 - have Eq:=f_equal(extract 127 64)(NutProof.MULHighArithmetic.MULHighArithmetic.mixed_extended_product l r LS RS).
   rewrite !(RFMultiply.extract_low 127 64 128 _ Logic.eq_refl)in Eq. exact Eq.
 - have Eq:=f_equal(extract 127 64)(NutProof.MULHighArithmetic.MULHighArithmetic.unsigned_extended_product l r LS RS).
   rewrite(RFMultiply.extract_low 127 64 128 _ Logic.eq_refl)in Eq. exact Eq.
Qed.
End MULHighModeArithmetic.

Print Assumptions DUTMULWResult.actual_result.
Print Assumptions DUTMULWInputLookup.actual_inputs.
Print Assumptions MULHighModeArithmetic.encoded_high.
