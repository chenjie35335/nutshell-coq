From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTAdd64Cone OriginalX0Assertion MUL64Arithmetic.
From NutProof Require DUTMULProductBindings DUTMULProductTypes.
Module DUTMULProduct.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size NutProof.DUTMULProductBindings.DUTMULProductBindings.statements ->nth (@Sskip VarOrder.T) NutProof.DUTMULProductBindings.DUTMULProductBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.DUTMULProductBindings.DUTMULProductBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) NutProof.DUTMULProductBindings.DUTMULProductBindings.statements n Bound). }
 have Tag:ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.DUTMULProductBindings.DUTMULProductBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)NutProof.DUTMULProductBindings.DUTMULProductBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.

Theorem actual_product {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 64(Store.acc 44898%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MUL64Arithmetic.MUL64Arithmetic.calculate(Store.acc 44907%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 44906%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_18152 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_18154 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_18155 Logic.eq_refl Logic.eq_refl.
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
 have PS:size(LoFirrtl.Sfull_mul(Store.acc 44907%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 44906%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = 130 by rewrite LoFirrtl.size_Sfull_mul LS RS.
 rewrite VP(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ PS). exact(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_product_low64 _ _ LS RS).
Qed.
Print Assumptions actual_product.
End DUTMULProduct.
