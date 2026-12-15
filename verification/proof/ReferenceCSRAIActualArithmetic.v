From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTAdd64Cone OriginalX0Assertion LoExpressionFacts.
From NutProof Require ReferenceCSRAIActualBindings ReferenceRFIndexedRead SignedShift64Facts ReferenceBitwiseImmediatePaths.
Module ReferenceCSRAIActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size NutProof.ReferenceCSRAIActualBindings.ReferenceCSRAIActualBindings.statements ->nth (@Sskip VarOrder.T) NutProof.ReferenceCSRAIActualBindings.ReferenceCSRAIActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ReferenceCSRAIActualBindings.ReferenceCSRAIActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) NutProof.ReferenceCSRAIActualBindings.ReferenceCSRAIActualBindings.statements n Bound). }
 have Tag:ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceCSRAIActualBindings.ReferenceCSRAIActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)NutProof.ReferenceCSRAIActualBindings.ReferenceCSRAIActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.

Definition calculate:=NutProof.SignedShift64Facts.SignedShift64Facts.calculate.
Theorem actual_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 26015%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate(Store.acc 26022%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_40140 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_40141 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_40142 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_40143 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_40144 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 5 lo_module_0_stmt_40145 Logic.eq_refl Logic.eq_refl.
 have LT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 26022%num ltac:(vm_compute;tauto).
 have RT:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 23896%num Logic.eq_refl.
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V0. rewrite LT in T0.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite T0 in T1,V1.
 change(Store.acc 26020%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 26021%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V1.
 rewrite V0 dut_fit_uint_low(NutProof.SignedShift64Facts.SignedShift64Facts.fit_signed64 _ (size_low _ _))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite ?RT in T2,V2.
 change(Store.acc 26019%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V2.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite Extract dut_fit_uint_low low_low in V2;last reflexivity.
 rewrite LoExpressionFacts.value_binary in V3. cbn[LoFirrtl.type_of_fexpr]in T3,V3. rewrite T1 T2 in T3,V3.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V1 V2 in V3.
 change(Store.acc 26018%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(NutProof.SignedShift64Facts.SignedShift64Facts.native(Store.acc 26022%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V3.
 rewrite NutProof.SignedShift64Facts.SignedShift64Facts.fit_native in V3.
 cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T3 in T4,V4.
 change(Store.acc 26017%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 26018%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V4.
 cbn[LoFirrtl.type_of_fexpr]in V5. rewrite T4 in V5.
 change(Store.acc 26015%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 26017%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V5.
 rewrite V5 V4 V3 !dut_fit_uint_low low_low;try reflexivity.
 all:repeat constructor.
Qed.
Print Assumptions actual_value.
End ReferenceCSRAIActualArithmetic.
