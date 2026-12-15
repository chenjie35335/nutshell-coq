From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTAdd64Cone OriginalX0Assertion ReferenceComparisonArithmetic.
From NutProof Require ReferenceComparisonActualBindings ReferenceRFIndexedRead.
Module ReferenceComparisonActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size NutProof.ReferenceComparisonActualBindings.ReferenceComparisonActualBindings.statements ->nth (@Sskip VarOrder.T) NutProof.ReferenceComparisonActualBindings.ReferenceComparisonActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ReferenceComparisonActualBindings.ReferenceComparisonActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) NutProof.ReferenceComparisonActualBindings.ReferenceComparisonActualBindings.statements n Bound). }
 have Tag:ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceComparisonActualBindings.ReferenceComparisonActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)NutProof.ReferenceComparisonActualBindings.ReferenceComparisonActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.
Theorem unsigned_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 33745%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zext 63[::(to_Zpos(low 64(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) <? to_Zpos(low 64(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))%Z].
Proof.
 apply (ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.unsigned_result choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 - constructor;first exact(equation view 0 lo_module_0_stmt_31400 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 1 lo_module_0_stmt_31401 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 2 lo_module_0_stmt_31402 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 3 lo_module_0_stmt_31403 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 4 lo_module_0_stmt_31404 Logic.eq_refl Logic.eq_refl).
   constructor.
 - exact(ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto)).
 - exact(ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto)).
Qed.
Theorem signed_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 33823%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zext 63[::(to_Z(low 64(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) <? to_Z(low 64(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))%Z].
Proof.
 apply (ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.signed_result choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 - constructor;first exact(equation view 5 lo_module_0_stmt_31323 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 6 lo_module_0_stmt_31324 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 7 lo_module_0_stmt_31325 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 8 lo_module_0_stmt_31326 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 9 lo_module_0_stmt_31327 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 10 lo_module_0_stmt_31328 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 11 lo_module_0_stmt_31329 Logic.eq_refl Logic.eq_refl).
   constructor.
 - exact(ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto)).
 - exact(ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto)).
Qed.
Print Assumptions unsigned_value.
Print Assumptions signed_value.
End ReferenceComparisonActualArithmetic.
