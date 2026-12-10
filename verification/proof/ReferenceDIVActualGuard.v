From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceDIVActualSelection ReferenceDIVOverflowConstants ReferenceDIVActualTypes UIntForwardingFacts.
Module ReferenceDIVActualGuard.
Module Q:=ReferenceDIVCoreArithmetic.ReferenceDIVCoreArithmetic.
Module T:=ReferenceDIVActualTypes.ReferenceDIVActualTypes.
Module R:=ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma compare64 sink left right l r:
 TE.vtyp left(V.view_types view)=Fuint 64 ->TE.vtyp right(V.view_types view)=Fuint 64 ->
 size l=64 ->size r=64 ->Store.acc left(L.lane_store view)=l ->Store.acc right(L.lane_store view)=r ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](V.view_types view)(L.lane_store view)sink
 (@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T left)(@Eref VarOrder.T right)) ->
 Store.acc sink(L.lane_store view)=[::l==r].
Proof.
 move=>LT RT LW RW Left Right Node.
 have[_ Value]:=P.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT RT !P.value_ref Left Right in Value.
 change(Store.acc sink(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq l r))in Value.
 cbn[LoFirrtl.binop_bcmp]in Value. rewrite LW RW ?maxnn ?subnn ?zext0 in Value.
 change(Store.acc sink(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::l==r])in Value.
 destruct(l==r);exact Value.
Qed.
Theorem actual_guard:
 Store.acc 23170%num(L.lane_store view)=[::R.exceptional_pair(Store.acc 20102%num(L.lane_store view))(Store.acc 22466%num(L.lane_store view))].
Proof.
 have E12:=Q.equation view 12 lo_module_0_stmt_43206 Logic.eq_refl Logic.eq_refl.
 have E13:=Q.equation view 13 lo_module_0_stmt_43207 Logic.eq_refl Logic.eq_refl.
 have E14:=Q.equation view 14 lo_module_0_stmt_43208 Logic.eq_refl Logic.eq_refl.
 have E15:=Q.equation view 15 lo_module_0_stmt_43209 Logic.eq_refl Logic.eq_refl.
 have E16:=Q.equation view 16 lo_module_0_stmt_43210 Logic.eq_refl Logic.eq_refl.
 have E17:=Q.equation view 17 lo_module_0_stmt_43211 Logic.eq_refl Logic.eq_refl.
 have LA:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have RB:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have[AT AV]:=P.node_legacy _ _ _ _ _ _ _ E12 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in AT,AV. rewrite LA in AT,AV.
 change(Store.acc 23178%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(L.lane_store view)))in AV.
 rewrite P.fit_uint_low in AV.
 have[CT CV]:=P.node_legacy _ _ _ _ _ _ _ E14 Logic.eq_refl.
 change(TE.vtyp 23175%num(V.view_types view)=Fuint 64)in CT.
 change(Store.acc 23175%num(L.lane_store view)=ones 64)in CV.
 have[BT BV]:=P.node_legacy _ _ _ _ _ _ _ E15 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in BT,BV. rewrite RB in BT,BV.
 change(Store.acc 23176%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(L.lane_store view)))in BV.
 rewrite P.fit_uint_low in BV.
 have LC:=T.type64 view 23177%num ltac:(cbn[T.targets64 List.In];tauto).
 have LeftCompare:=compare64 23174%num 23178%num 23177%num _ _ AT LC(size_low 64 _)(R.constant_width)AV
 (ReferenceDIVOverflowConstants.ReferenceDIVOverflowConstants.comparison_constant view)E13.
 have RightCompare:=compare64 23173%num 23176%num 23175%num _ _ BT CT(size_low 64 _)(size_ones 64)BV CV E16.
 have LT:=T.type1 view 23174%num ltac:(cbn[T.targets1 List.In];tauto).
 have RT:=T.type1 view 23173%num ltac:(cbn[T.targets1 List.In];tauto).
 have[_ Guard]:=P.node_legacy _ _ _ _ _ _ _ E17 Logic.eq_refl.
 rewrite value_binary in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard.
 rewrite LT RT !P.value_ref LeftCompare RightCompare in Guard.
 cbn[LoFirrtl.ebinop_op]in Guard.
 change(Store.acc 23170%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)
 (andB[::low 64(Store.acc 20102%num(L.lane_store view))==R.erroneous_minimum]
 [::low 64(Store.acc 22466%num(L.lane_store view))==ones 64]))in Guard.
 rewrite UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB in Guard.
 exact Guard.
Qed.
Theorem actual_value:
 Store.acc 23163%num(L.lane_store view)=R.reference_calculate(Store.acc 20102%num(L.lane_store view))(Store.acc 22466%num(L.lane_store view)).
Proof.
 rewrite(ReferenceDIVActualSelection.ReferenceDIVActualSelection.actual_value view)
 /ReferenceDIVActualSelection.ReferenceDIVActualSelection.calculate actual_guard
 /R.reference_calculate.
 case:(low 64(Store.acc 22466%num(L.lane_store view))==zeros 64);
 case:(R.exceptional_pair(Store.acc 20102%num(L.lane_store view))(Store.acc 22466%num(L.lane_store view)));reflexivity.
Qed.
Theorem actual_value_outside_exact_pair:
 R.exceptional_pair(Store.acc 20102%num(L.lane_store view))(Store.acc 22466%num(L.lane_store view))=false ->
 Store.acc 23163%num(L.lane_store view)=R.isa_calculate(Store.acc 20102%num(L.lane_store view))(Store.acc 22466%num(L.lane_store view)).
Proof. move=>Outside. rewrite actual_value. exact(R.outside_exact_pair _ _ Outside). Qed.
End Actual.
Print Assumptions actual_guard.
Print Assumptions actual_value.
Print Assumptions actual_value_outside_exact_pair.
End ReferenceDIVActualGuard.
