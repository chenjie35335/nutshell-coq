From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTAdd64Cone OriginalX0Assertion MUL64Arithmetic.
From NutProof Require ReferenceDIVWActualBindings ReferenceRFIndexedRead MULHighArithmetic ReferenceRFStandardSourceLeaves.
Module ReferenceDIVWCoreArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size NutProof.ReferenceDIVWActualBindings.ReferenceDIVWActualBindings.statements ->nth (@Sskip VarOrder.T) NutProof.ReferenceDIVWActualBindings.ReferenceDIVWActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ReferenceDIVWActualBindings.ReferenceDIVWActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) NutProof.ReferenceDIVWActualBindings.ReferenceDIVWActualBindings.statements n Bound). }
 have Tag:ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceDIVWActualBindings.ReferenceDIVWActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)NutProof.ReferenceDIVWActualBindings.ReferenceDIVWActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.


Definition calculate left right:=low 32(sdivB(low 32 left)(low 32 right)).
Theorem actual_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 22732%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_43616 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_43617 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_43618 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_43619 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_43620 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 5 lo_module_0_stmt_43621 Logic.eq_refl Logic.eq_refl.
 have E6:=equation view 6 lo_module_0_stmt_43622 Logic.eq_refl Logic.eq_refl.
 have E7:=equation view 7 lo_module_0_stmt_43623 Logic.eq_refl Logic.eq_refl.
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
 change(Store.acc 22749%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V0.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite RT in T2,V2.
 change(Store.acc 22748%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V2.
 cbn[LoFirrtl.type_of_fexpr]in T1,T3.
 change(Store.acc 22742%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 22749%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V1.
 change(Store.acc 22740%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 22748%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V3.
 have LS:size(Store.acc 22742%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite V1 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have RS:size(Store.acc 22740%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite V3 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T1 in T4,V4.
 cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T3 in T5,V5.
 change(Store.acc 22747%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 32)(Store.acc 22742%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V4.
 change(Store.acc 22746%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 32)(Store.acc 22740%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V5.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ LS)in V4. rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ RS)in V5.
 rewrite LoExpressionFacts.value_binary in V6. cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T4 T5 in T6,V6.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V6.
 change(Store.acc 22745%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 33)(sext 1(sdivB(Store.acc 22747%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22746%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))))in V6.
 have PS:size(sext 1(sdivB(Store.acc 22747%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22746%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))=33 by rewrite size_sext size_sdivB V4 LS.
 rewrite(@NutProof.MUL64Arithmetic.MUL64Arithmetic.signed_fit_exact _ _ PS)in V6.
 cbn[LoFirrtl.type_of_fexpr]in V7.
 change(Store.acc 22732%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 22745%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V7.
 rewrite -(@low_as_extract 32 _ Logic.eq_refl)in V7.
 rewrite V7 V6 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 32)) V4 V5 V1 V3 V0 V2 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite -!(@low_as_extract 32 _ Logic.eq_refl) !(low_low _ (Logic.eq_refl true:32<=64)) !low_low /calculate;try reflexivity. all: try reflexivity.
 have SW:size(sdivB(low 32(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 32(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))=32 by rewrite size_sdivB size_low.
 have Keep:=low_size(sdivB(low 32(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 32(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))).
 rewrite SW in Keep.
 by rewrite /sext (@low_size_cat 32 _ _ SW) Keep.
Qed.
Print Assumptions actual_value.
End ReferenceDIVWCoreArithmetic.
