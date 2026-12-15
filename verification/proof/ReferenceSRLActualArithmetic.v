From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTAdd64Cone OriginalX0Assertion LoExpressionFacts.
From NutProof Require ReferenceSRLActualBindings ReferenceRFIndexedRead.
Module ReferenceSRLActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size NutProof.ReferenceSRLActualBindings.ReferenceSRLActualBindings.statements ->nth (@Sskip VarOrder.T) NutProof.ReferenceSRLActualBindings.ReferenceSRLActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ReferenceSRLActualBindings.ReferenceSRLActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) NutProof.ReferenceSRLActualBindings.ReferenceSRLActualBindings.statements n Bound). }
 have Tag:ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceSRLActualBindings.ReferenceSRLActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)NutProof.ReferenceSRLActualBindings.ReferenceSRLActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.
Definition calculate left right:=low 64(LoFirrtl.ebinop_op Bdshr(Fuint 64)(Fuint 6)(low 64 left)(low 6 right)).
Theorem actual_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 29632%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_36029 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_36030 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_36031 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_36032 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_36033 Logic.eq_refl Logic.eq_refl.
 have RT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have LT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite RT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V0. rewrite RT in T0.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite ?T0 in T1,V1.
 change(Store.acc 29634%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 29636%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V1.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite Extract V0 !dut_fit_uint_low !low_low in V1;last reflexivity.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite LT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V2. rewrite LT in T2.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V3. cbn[LoFirrtl.type_of_fexpr]in T3,V3. rewrite T1 T2 in T3,V3.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V1 V2 dut_fit_uint_low in V3.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in V4. rewrite ?T3 in V4.
 change(Store.acc 29632%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 29633%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V4.
 rewrite V4 V3 !dut_fit_uint_low !low_low;try reflexivity.
 all: repeat constructor.
Qed.
Print Assumptions actual_value.
End ReferenceSRLActualArithmetic.
