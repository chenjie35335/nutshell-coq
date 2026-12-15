From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTAdd64Cone OriginalX0Assertion MUL64Arithmetic.
From NutProof Require ReferenceDIVActualBindings ReferenceRFIndexedRead MULHighArithmetic ReferenceRFStandardSourceLeaves.
Module ReferenceDIVCoreArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size NutProof.ReferenceDIVActualBindings.ReferenceDIVActualBindings.statements ->nth (@Sskip VarOrder.T) NutProof.ReferenceDIVActualBindings.ReferenceDIVActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ReferenceDIVActualBindings.ReferenceDIVActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) NutProof.ReferenceDIVActualBindings.ReferenceDIVActualBindings.statements n Bound). }
 have Tag:ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceDIVActualBindings.ReferenceDIVActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)NutProof.ReferenceDIVActualBindings.ReferenceDIVActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.


Definition calculate left right:=low 64(sdivB(low 64 left)(low 64 right)).
Theorem actual_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 23168%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_43194 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_43195 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_43196 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_43197 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_43198 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 5 lo_module_0_stmt_43199 Logic.eq_refl Logic.eq_refl.
 have LT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have RT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0.
 change(Store.acc 23186%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V0.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite T0 in T1,V1.
 change(Store.acc 23184%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 23186%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite RT in T2,V2.
 change(Store.acc 23185%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3. rewrite T2 in T3,V3.
 change(Store.acc 23183%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 23185%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V3.
 have LS:size(Store.acc 23186%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite V0 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have RS:size(Store.acc 23185%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite V2 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ LS)in V1. rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ RS)in V3.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T1 T3 in T4,V4.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V4.
 change(Store.acc 23182%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(sext 1(sdivB(Store.acc 23184%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23183%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))))in V4.
 have PS:size(sext 1(sdivB(Store.acc 23184%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23183%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))=65 by rewrite size_sext size_sdivB V1 LS.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ PS)in V4.
 cbn[LoFirrtl.type_of_fexpr]in V5.
 change(Store.acc 23168%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 23182%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V5.
 rewrite -(@low_as_extract 64 _ Logic.eq_refl)in V5.
 rewrite V5 V4 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 64)) V1 V3 V0 V2 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 have SW:size(sdivB(low 64(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 64(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))=64 by rewrite size_sdivB size_low.
 have Keep:=low_size(sdivB(low 64(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 64(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))).
 rewrite SW in Keep.
 by rewrite /calculate /sext (@low_size_cat 64 _ _ SW) Keep.
Qed.
Print Assumptions actual_value.
End ReferenceDIVCoreArithmetic.
