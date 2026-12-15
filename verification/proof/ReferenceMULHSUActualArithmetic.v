(* Corrected Ucvt UInt-zero-extension ABI only.  Never reuse old-ABI proof .vo files for this module. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTAdd64Cone OriginalX0Assertion MUL64Arithmetic.
From NutProof Require ReferenceMULHSUActualBindings ReferenceRFIndexedRead ReferenceRFStandardSourceLeaves.
Module ReferenceMULHSUActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size NutProof.ReferenceMULHSUActualBindings.ReferenceMULHSUActualBindings.statements ->nth (@Sskip VarOrder.T) NutProof.ReferenceMULHSUActualBindings.ReferenceMULHSUActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ReferenceMULHSUActualBindings.ReferenceMULHSUActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) NutProof.ReferenceMULHSUActualBindings.ReferenceMULHSUActualBindings.statements n Bound). }
 have Tag:ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceMULHSUActualBindings.ReferenceMULHSUActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)NutProof.ReferenceMULHSUActualBindings.ReferenceMULHSUActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.


Definition calculate left right:=extract 127 64(LoFirrtl.Sfull_mul(low 64 left)(zext 1(low 64 right))).
Theorem actual_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 23338%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_43039 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_43040 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_43041 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_43042 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_43043 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 5 lo_module_0_stmt_43044 Logic.eq_refl Logic.eq_refl.
 have E6:=equation view 6 lo_module_0_stmt_43045 Logic.eq_refl Logic.eq_refl.
 have E7:=equation view 7 lo_module_0_stmt_43046 Logic.eq_refl Logic.eq_refl.
 have E8:=equation view 8 lo_module_0_stmt_43047 Logic.eq_refl Logic.eq_refl.
 have E9:=equation view 9 lo_module_0_stmt_43048 Logic.eq_refl Logic.eq_refl.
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
 have[T8 V8]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E8 Logic.eq_refl.
 have[T9 V9]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E9 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0.
 change(Store.acc 23347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V0.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite T0 in T1,V1.
 change(Store.acc 23345%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 23347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite RT in T2,V2.
 change(Store.acc 23346%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3. rewrite T2 in T3,V3.
 change(Store.acc 23344%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(LoFirrtl.eunop_op Ucvt(TE.vtyp 23346%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(Store.acc 23346%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V3.
 rewrite T2 in V3.
 change(Store.acc 23344%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(zext 1(Store.acc 23346%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V3.
 have LS:size(Store.acc 23347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 by rewrite V0 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have RS:size(Store.acc 23346%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 by rewrite V2 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have RZ:size(zext 1(Store.acc 23346%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))= 65 by rewrite size_zext RS.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ LS)in V1. rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ RZ)in V3.
 have CLS:size(Store.acc 23345%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 by rewrite V1 LS.
 have CRS:size(Store.acc 23344%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 65 by rewrite V3 RZ.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T1 T3 in T4,V4.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V4.
 change(Store.acc 23343%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 129)(LoFirrtl.Sfull_mul(Store.acc 23345%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23344%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V4.
 have PS:size(LoFirrtl.Sfull_mul(Store.acc 23345%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23344%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = 129 by rewrite LoFirrtl.size_Sfull_mul CLS CRS.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ PS)in V4.
 have ProductWidth:size(Store.acc 23343%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 129 by rewrite V4 PS.
 cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T4 in T5,V5.
 change(Store.acc 23342%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 128)(low(size(Store.acc 23343%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 23343%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V5.
 rewrite ProductWidth in V5.
 have TailWidth:size(Store.acc 23342%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 128 by rewrite V5 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T5 in T6,V6.
 change(Store.acc 23341%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 128)(Store.acc 23342%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V6.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ TailWidth)in V6.
 cbn[LoFirrtl.type_of_fexpr]in T7,V7. rewrite T6 in T7,V7.
 change(Store.acc 23340%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 128)(Store.acc 23341%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V7.
 cbn[LoFirrtl.type_of_fexpr]in T8.
 change(Store.acc 23339%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 127 64(Store.acc 23340%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V8.
 cbn[LoFirrtl.type_of_fexpr]in V9. rewrite T8 in V9.
 change(Store.acc 23338%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23339%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V9.
 have ExtractFit:forall word,low 64(extract 127 64 word)=extract 127 64 word.
 { move=>word. have Width:size(extract 127 64 word)= 64 by rewrite size_extract.
   rewrite -{1}Width. exact(low_size _). }
 rewrite V9 V8 V7 V6 V5 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))
 !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 127 64 128 _ Logic.eq_refl) ExtractFit.
 rewrite V4 V1 V3 V0 V2 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. reflexivity.
Qed.
Print Assumptions actual_value.
End ReferenceMULHSUActualArithmetic.
