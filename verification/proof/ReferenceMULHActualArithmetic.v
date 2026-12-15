From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTAdd64Cone OriginalX0Assertion MUL64Arithmetic.
From NutProof Require ReferenceMULHActualBindings ReferenceRFIndexedRead MULHighArithmetic ReferenceRFStandardSourceLeaves.
Module ReferenceMULHActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size NutProof.ReferenceMULHActualBindings.ReferenceMULHActualBindings.statements ->nth (@Sskip VarOrder.T) NutProof.ReferenceMULHActualBindings.ReferenceMULHActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ReferenceMULHActualBindings.ReferenceMULHActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) NutProof.ReferenceMULHActualBindings.ReferenceMULHActualBindings.statements n Bound). }
 have Tag:ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceMULHActualBindings.ReferenceMULHActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)NutProof.ReferenceMULHActualBindings.ReferenceMULHActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.


Definition calculate:=MULHighArithmetic.MULHighArithmetic.signed64.
Theorem actual_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 23421%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_42961 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_42962 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_42963 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_42964 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_42965 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 5 lo_module_0_stmt_42966 Logic.eq_refl Logic.eq_refl.
 have E6:=equation view 6 lo_module_0_stmt_42967 Logic.eq_refl Logic.eq_refl.
 have E7:=equation view 7 lo_module_0_stmt_42968 Logic.eq_refl Logic.eq_refl.
 have LT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have RT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 have[T6 V6]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E6 Logic.eq_refl.
 have[T7 V7]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E7 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0.
 change(Store.acc 23428%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V0.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite T0 in T1,V1.
 change(Store.acc 23426%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 23428%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite RT in T2,V2.
 change(Store.acc 23427%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3. rewrite T2 in T3,V3.
 change(Store.acc 23425%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 23427%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V3.
 have LS:size(Store.acc 23428%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite V0 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have RS:size(Store.acc 23427%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite V2 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ LS)in V1. rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ RS)in V3.
 have CLS:size(Store.acc 23426%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite V1 LS.
 have CRS:size(Store.acc 23425%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite V3 RS.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T1 T3 in T4,V4.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V4.
 change(Store.acc 23424%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 128)(LoFirrtl.Sfull_mul(Store.acc 23426%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23425%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V4.
 have PS:size(LoFirrtl.Sfull_mul(Store.acc 23426%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23425%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = 128 by rewrite LoFirrtl.size_Sfull_mul CLS CRS.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ PS)in V4.
 cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T4 in T5,V5.
 change(Store.acc 23423%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 128)(Store.acc 23424%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V5.
 cbn[LoFirrtl.type_of_fexpr]in T6.
 change(Store.acc 23422%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 127 64(Store.acc 23423%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V6.
 cbn[LoFirrtl.type_of_fexpr]in V7. rewrite T6 in V7.
 change(Store.acc 23421%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23422%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V7.
 rewrite V7 V6 V5 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (Logic.eq_refl true:64<=64))
 (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 127 64 128 _ Logic.eq_refl).
 have ExtractFit:forall word,low 64(extract 127 64 word)=extract 127 64 word.
 { move=>word. have EWSize:size(extract 127 64 word)=64 by rewrite size_extract.
   rewrite -{1}EWSize. exact(low_size _). }
 rewrite ExtractFit.
 rewrite V4 V1 V3 V0 V2 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. reflexivity.
Qed.
Print Assumptions actual_value.
End ReferenceMULHActualArithmetic.
