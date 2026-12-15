From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTAdd64Cone OriginalX0Assertion MUL64Arithmetic.
From NutProof Require DUTMULProduct DUTMULProductBindings DUTMULProductTypes.
Module DUTMULProductInputs.





Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_casts {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 44907%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(Store.acc 44900%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 44906%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(Store.acc 44899%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E0:=NutProof.DUTMULProduct.DUTMULProduct.equation view 0 lo_module_0_stmt_18152 Logic.eq_refl Logic.eq_refl.
 have E1:=NutProof.DUTMULProduct.DUTMULProduct.equation view 1 lo_module_0_stmt_18154 Logic.eq_refl Logic.eq_refl.
 have E2:=NutProof.DUTMULProduct.DUTMULProduct.equation view 2 lo_module_0_stmt_18155 Logic.eq_refl Logic.eq_refl.
 have LT:=DUTMULProductTypes.DUTMULProductTypes.field_type view 44900%num(Fuint 65)(or_introl Logic.eq_refl).
 have RT:=DUTMULProductTypes.DUTMULProductTypes.field_type view 44899%num(Fuint 65)(or_intror(or_introl Logic.eq_refl)).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0,T1,V1. rewrite LT in T0,V0. rewrite RT in T1,V1.
 change(Store.acc 44907%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(Store.acc 44900%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V0.
 change(Store.acc 44906%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(Store.acc 44899%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V1.
 exact(conj V0 V1).
Qed.
Theorem actual_product_width {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 size(Store.acc 44898%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 130.
Proof.
 have E0:=NutProof.DUTMULProduct.DUTMULProduct.equation view 0 lo_module_0_stmt_18152 Logic.eq_refl Logic.eq_refl.
 have E1:=NutProof.DUTMULProduct.DUTMULProduct.equation view 1 lo_module_0_stmt_18154 Logic.eq_refl Logic.eq_refl.
 have E2:=NutProof.DUTMULProduct.DUTMULProduct.equation view 2 lo_module_0_stmt_18155 Logic.eq_refl Logic.eq_refl.
 have LT:=DUTMULProductTypes.DUTMULProductTypes.field_type view 44900%num(Fuint 65)(or_introl Logic.eq_refl).
 have RT:=DUTMULProductTypes.DUTMULProductTypes.field_type view 44899%num(Fuint 65)(or_intror(or_introl Logic.eq_refl)).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0,T1,V1. rewrite LT in T0,V0. rewrite RT in T1,V1.
 change(Store.acc 44907%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(Store.acc 44900%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V0.
 change(Store.acc 44906%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 65)(Store.acc 44899%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V1.
 have LS:size(Store.acc 44907%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=65 by rewrite V0 NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_size.
 have RS:size(Store.acc 44906%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=65 by rewrite V1 NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_size.
 have[TP VP]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in VP. cbn[LoFirrtl.type_of_fexpr]in VP. rewrite T0 T1 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VP.
 change(Store.acc 44898%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 130)(LoFirrtl.Sfull_mul(Store.acc 44907%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 44906%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in VP.
 by rewrite VP NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_size.
Qed.
Theorem actual_product_from_inputs {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 size(Store.acc 44900%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=65 ->
 size(Store.acc 44899%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=65 ->
 low 64(Store.acc 44898%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MUL64Arithmetic.MUL64Arithmetic.calculate(Store.acc 44900%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 44899%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>LS RS. have[C0 C1]:=actual_casts view.
 rewrite(NutProof.DUTMULProduct.DUTMULProduct.actual_product view)C0 C1(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ LS)(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ RS). reflexivity.
Qed.
Print Assumptions actual_product_from_inputs.
End DUTMULProductInputs.
