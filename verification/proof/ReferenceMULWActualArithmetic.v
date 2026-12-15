From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTAdd64Cone OriginalX0Assertion MULW64Arithmetic.
From NutProof Require ReferenceMULWActualBindings ReferenceRFIndexedRead Word32SignExtensionCone Word32SignExtensionFacts.
Module ReferenceMULWActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size NutProof.ReferenceMULWActualBindings.ReferenceMULWActualBindings.statements ->nth (@Sskip VarOrder.T) NutProof.ReferenceMULWActualBindings.ReferenceMULWActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ReferenceMULWActualBindings.ReferenceMULWActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) NutProof.ReferenceMULWActualBindings.ReferenceMULWActualBindings.statements n Bound). }
 have Tag:ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceMULWActualBindings.ReferenceMULWActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)NutProof.ReferenceMULWActualBindings.ReferenceMULWActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.
Definition calculate:=MULW64Arithmetic.MULW64Arithmetic.calculate.
Theorem actual_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 22823%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_43535 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_43536 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_43537 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_43538 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_43539 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 5 lo_module_0_stmt_43540 Logic.eq_refl Logic.eq_refl.
 have E6:=equation view 6 lo_module_0_stmt_43541 Logic.eq_refl Logic.eq_refl.
 have E7:=equation view 7 lo_module_0_stmt_43542 Logic.eq_refl Logic.eq_refl.
 have E8:=equation view 8 lo_module_0_stmt_43543 Logic.eq_refl Logic.eq_refl.
 have E9:=equation view 9 lo_module_0_stmt_43544 Logic.eq_refl Logic.eq_refl.
 have E10:=equation view 10 lo_module_0_stmt_43545 Logic.eq_refl Logic.eq_refl.
 have LT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have RT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T10 V10]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E10 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0.
 change(Store.acc 22833%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V0.
 cbn[LoFirrtl.type_of_fexpr]in T1.
 change(Store.acc 22831%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 22833%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite RT in T2,V2.
 change(Store.acc 22832%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3.
 change(Store.acc 22830%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 22832%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V3.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T1 T3 in T4,V4.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V4.
 change(Store.acc 22829%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(full_mul(Store.acc 22831%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22830%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V4.
 have[T9 V9]:=Word32SignExtensionCone.Word32SignExtensionCone.value choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)22829%num 22825%num 22828%num 22827%num 22826%num 22824%num T4 E5 E6 E7 E8 E9.
 cbn[LoFirrtl.type_of_fexpr]in V10. rewrite T9 in V10.
 change(Store.acc 22823%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22824%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V10.
 rewrite V10 V9 dut_fit_uint_low Word32SignExtensionFacts.Word32SignExtensionFacts.low64.
 rewrite /calculate MULW64Arithmetic.MULW64Arithmetic.reference32 /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate V4 V1 V3 V0 V2 !dut_fit_uint_low.
 rewrite -!(@low_as_extract 32 _ Logic.eq_refl) !(low_low _ (Logic.eq_refl true:32<=64)) !low_low;reflexivity.
Qed.
Print Assumptions actual_value.
End ReferenceMULWActualArithmetic.
