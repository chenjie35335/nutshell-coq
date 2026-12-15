From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTAdd64Cone OriginalX0Assertion ReferenceADDArithmetic.
From NutProof Require ReferenceADDActualBindings ReferenceRFIndexedRead.
Module ReferenceADDActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size NutProof.ReferenceADDActualBindings.ReferenceADDActualBindings.statements ->nth (@Sskip VarOrder.T) NutProof.ReferenceADDActualBindings.ReferenceADDActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ReferenceADDActualBindings.ReferenceADDActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) NutProof.ReferenceADDActualBindings.ReferenceADDActualBindings.statements n Bound). }
 have Tag:ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceADDActualBindings.ReferenceADDActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)NutProof.ReferenceADDActualBindings.ReferenceADDActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.
Theorem actual_sum {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 to_Zpos(Store.acc 33902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=
 ((to_Zpos(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))+
 to_Zpos(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) mod 2^64)%Z.
Proof.
 have E0:=equation view 0 lo_module_0_stmt_31248 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_31249 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_31250 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_31251 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_31252 Logic.eq_refl Logic.eq_refl.
 have LeftType:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have [T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LeftType in T0,V0.
 change(Store.acc 33906%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V0.
 have S0:size(Store.acc 33906%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite V0 dut_fit_uint_low size_low.
 have RightType:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have [T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite RightType in T1,V1.
 change(Store.acc 33905%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V1.
 have S1:size(Store.acc 33905%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite V1 dut_fit_uint_low size_low.
 have Sum:=reference_add_arithmetic _ _ _ _ _ E2 E3 T0 T1 S0 S1.
 have [OutType Out]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have [AddType Add]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in AddType. rewrite T0 T1 in AddType.
 have [TailType Tail]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TailType. rewrite AddType in TailType.
 cbn[LoFirrtl.type_of_fexpr]in OutType,Out. rewrite TailType in Out.
 change(Store.acc 33902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 33903%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Out.
 rewrite Out dut_fit_uint_low -to_Zpos_mod_pow2 Sum Z.mod_mod;last discriminate.
 rewrite V0 V1 !dut_fit_uint_low -!to_Zpos_mod_pow2.
 rewrite -Z.add_mod;[reflexivity|discriminate].
Qed.
Print Assumptions actual_sum.
End ReferenceADDActualArithmetic.
