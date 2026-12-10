From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceREMCoreArithmetic ReferenceREMActualTypes ReferenceREMActualSelection SignedRemainderZeroCases UIntForwardingFacts.
Module ReferenceREMOverflowGuard.
Module Q:=ReferenceREMCoreArithmetic.ReferenceREMCoreArithmetic.
Module T:=ReferenceREMActualTypes.ReferenceREMActualTypes.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem active_guard_minus_one:
 is_zero(Store.acc 22994%num(L.lane_store view))=false ->
 low 64(Store.acc 22466%num(L.lane_store view))=ones 64.
Proof.
 move=>Active.
 have EL:=Q.equation view 12 lo_module_0_stmt_43378 Logic.eq_refl Logic.eq_refl.
 have EC:=Q.equation view 13 lo_module_0_stmt_43379 Logic.eq_refl Logic.eq_refl.
 have ER:=Q.equation view 14 lo_module_0_stmt_43380 Logic.eq_refl Logic.eq_refl.
 have EE:=Q.equation view 15 lo_module_0_stmt_43381 Logic.eq_refl Logic.eq_refl.
 have EG:=Q.equation view 16 lo_module_0_stmt_43382 Logic.eq_refl Logic.eq_refl.
 have[LT _]:=P.node_legacy _ _ _ _ _ _ _ EL Logic.eq_refl.
 change(TE.vtyp 22996%num(V.view_types view)=Fuint 1)in LT.
 have RT:=T.type1 view 22995%num ltac:(cbn[T.targets1 List.In];tauto).
 have[_ Guard]:=P.node_legacy _ _ _ _ _ _ _ EG Logic.eq_refl.
 rewrite value_binary in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard.
 rewrite LT RT !P.value_ref in Guard.
 cbn[LoFirrtl.ebinop_op]in Guard. rewrite !zext0 in Guard.
 change(Store.acc 22994%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc 22996%num(L.lane_store view))(Store.acc 22995%num(L.lane_store view))))in Guard.
 rewrite UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB in Guard.
 have Conjunction:(head false(Store.acc 22996%num(L.lane_store view)) &&head false(Store.acc 22995%num(L.lane_store view)))=true.
 { rewrite Guard in Active. case C:(head false(Store.acc 22996%num(L.lane_store view)) &&head false(Store.acc 22995%num(L.lane_store view)));first reflexivity.
   rewrite C in Active. discriminate Active. }
 have/andP[_ RightOn]:=Conjunction.
 have[CT CV]:=P.node_legacy _ _ _ _ _ _ _ EC Logic.eq_refl.
 change(Store.acc 22997%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(ones 64))in CV.
 have Constant:Store.acc 22997%num(L.lane_store view)=ones 64.
 { rewrite CV. apply P.fit_at_width. exact(size_ones 64). }
 have RType:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have[AT AV]:=P.node_legacy _ _ _ _ _ _ _ ER Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in AT,AV. rewrite RType in AT,AV.
 change(Store.acc 22998%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(L.lane_store view)))in AV.
 rewrite P.fit_uint_low in AV.
 have[_ Compare]:=P.node_legacy _ _ _ _ _ _ _ EE Logic.eq_refl.
 rewrite value_binary in Compare. cbn[LoFirrtl.type_of_fexpr]in Compare.
 have CTyp:=T.type64 view 22997%num ltac:(cbn[T.targets64 List.In];tauto).
 rewrite AT CTyp !P.value_ref Constant AV in Compare.
 change(Store.acc 22995%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(low 64(Store.acc 22466%num(L.lane_store view)))(ones 64)))in Compare.
 cbn[LoFirrtl.binop_bcmp]in Compare. rewrite !size_low !size_ones ?maxnn ?subnn ?zext0 in Compare.
 change(Store.acc 22995%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::low 64(Store.acc 22466%num(L.lane_store view))==ones 64])in Compare.
 rewrite UIntForwardingFacts.UIntForwardingFacts.fit_one_head in Compare.
 rewrite Compare in RightOn. cbn in RightOn. apply/eqP. exact RightOn.
Qed.
Theorem actual_value:
 Store.acc 22988%num(L.lane_store view)=Q.calculate(Store.acc 20102%num(L.lane_store view))(Store.acc 22466%num(L.lane_store view)).
Proof.
 rewrite(ReferenceREMActualSelection.ReferenceREMActualSelection.actual_value view)/ReferenceREMActualSelection.ReferenceREMActualSelection.calculate.
 case Zero:(low 64(Store.acc 22466%num(L.lane_store view))==zeros 64).
 - have Word:low 64(Store.acc 22466%num(L.lane_store view))=zeros 64 by apply/eqP;exact Zero.
   rewrite /Q.calculate Word SignedRemainderZeroCases.SignedRemainderZeroCases.divisor_zero.
   by rewrite (low_low _ (leqnn 64)).
 - case Guard:(is_zero(Store.acc 22994%num(L.lane_store view)));first reflexivity.
   have Minus:=active_guard_minus_one Guard.
   rewrite /Q.calculate Minus(SignedRemainderZeroCases.SignedRemainderZeroCases.divisor_minus_one _ (size_low 64 _)).
   by rewrite low_zeros.
Qed.
End Actual.
Print Assumptions active_guard_minus_one.
Print Assumptions actual_value.
End ReferenceREMOverflowGuard.
