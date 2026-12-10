From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceREMWOperands ReferenceREMWCoreArithmetic ReferenceREMWActualTypes ReferenceREMWActualSelection SignedWordRemainderZeroCases UIntForwardingFacts.
Module ReferenceREMWOverflowGuard.
Module Q:=ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.
Module T:=ReferenceREMWActualTypes.ReferenceREMWActualTypes.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem active_guard_minus_one:
 is_zero(Store.acc 22551%num(L.lane_store view))=false ->
 low 32(Store.acc 22466%num(L.lane_store view))=ones 32.
Proof.
 move=>Active.
 have EL:=Q.equation view 12 lo_module_0_stmt_43808 Logic.eq_refl Logic.eq_refl.
 have EC:=Q.equation view 13 lo_module_0_stmt_43809 Logic.eq_refl Logic.eq_refl.
 have EE:=Q.equation view 14 lo_module_0_stmt_43810 Logic.eq_refl Logic.eq_refl.
 have EG:=Q.equation view 15 lo_module_0_stmt_43811 Logic.eq_refl Logic.eq_refl.
 have[LT _]:=P.node_legacy _ _ _ _ _ _ _ EL Logic.eq_refl.
 change(TE.vtyp 22553%num(V.view_types view)=Fuint 1)in LT.
 have RT:=T.type1 view 22552%num ltac:(cbn[T.targets1 List.In];tauto).
 have[_ Guard]:=P.node_legacy _ _ _ _ _ _ _ EG Logic.eq_refl.
 rewrite value_binary in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard.
 rewrite LT RT !P.value_ref in Guard.
 cbn[LoFirrtl.ebinop_op]in Guard. rewrite !zext0 in Guard.
 change(Store.acc 22551%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc 22553%num(L.lane_store view))(Store.acc 22552%num(L.lane_store view))))in Guard.
 rewrite UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB in Guard.
 have Conjunction:(head false(Store.acc 22553%num(L.lane_store view)) &&head false(Store.acc 22552%num(L.lane_store view)))=true.
 { rewrite Guard in Active. case C:(head false(Store.acc 22553%num(L.lane_store view)) &&head false(Store.acc 22552%num(L.lane_store view)));first reflexivity.
   rewrite C in Active. discriminate Active. }
 have/andP[_ RightOn]:=Conjunction.
 have[CT CV]:=P.node_legacy _ _ _ _ _ _ _ EC Logic.eq_refl.
 change(Store.acc 22554%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(ones 32))in CV.
 have Constant:Store.acc 22554%num(L.lane_store view)=ones 32.
 { rewrite CV. apply P.fit_at_width. exact(size_ones 32). }
 have AT:=T.type32 view 22555%num ltac:(cbn[T.targets32 List.In];tauto).
 have[_ AV]:=ReferenceREMWOperands.ReferenceREMWOperands.actual_inputs view.
 have[_ Compare]:=P.node_legacy _ _ _ _ _ _ _ EE Logic.eq_refl.
 rewrite value_binary in Compare. cbn[LoFirrtl.type_of_fexpr]in Compare.
 have CTyp:=T.type32 view 22554%num ltac:(cbn[T.targets32 List.In];tauto).
 rewrite AT CTyp !P.value_ref Constant AV in Compare.
 change(Store.acc 22552%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(low 32(Store.acc 22466%num(L.lane_store view)))(ones 32)))in Compare.
 cbn[LoFirrtl.binop_bcmp]in Compare. rewrite !size_low !size_ones ?maxnn ?subnn ?zext0 in Compare.
 change(Store.acc 22552%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::low 32(Store.acc 22466%num(L.lane_store view))==ones 32])in Compare.
 rewrite UIntForwardingFacts.UIntForwardingFacts.fit_one_head in Compare.
 rewrite Compare in RightOn. cbn in RightOn. apply/eqP. exact RightOn.
Qed.
Theorem actual_value:
 Store.acc 22541%num(L.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Q.calculate(Store.acc 20102%num(L.lane_store view))(Store.acc 22466%num(L.lane_store view))).
Proof.
 rewrite(ReferenceREMWActualSelection.ReferenceREMWActualSelection.actual_value view)/ReferenceREMWActualSelection.ReferenceREMWActualSelection.calculate /ReferenceREMWActualSelection.ReferenceREMWActualSelection.core.
 case Zero:(low 32(Store.acc 22466%num(L.lane_store view))==zeros 32).
 - have Word:low 32(Store.acc 22466%num(L.lane_store view))=zeros 32 by apply/eqP;exact Zero.
   rewrite /Q.calculate Word SignedWordRemainderZeroCases.SignedWordRemainderZeroCases.divisor_zero.
   by rewrite (low_low _ (leqnn 32)).
 - case Guard:(is_zero(Store.acc 22551%num(L.lane_store view)));first reflexivity.
   have Minus:=active_guard_minus_one Guard.
   rewrite /Q.calculate Minus(SignedWordRemainderZeroCases.SignedWordRemainderZeroCases.divisor_minus_one _ (size_low 32 _)).
   by rewrite low_zeros.
Qed.
End Actual.
Print Assumptions active_guard_minus_one.
Print Assumptions actual_value.
End ReferenceREMWOverflowGuard.
