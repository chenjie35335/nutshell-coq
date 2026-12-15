From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceREMWOperands ReferenceREMWCoreArithmetic ReferenceREMWActualTypes ReferenceREMWActualSelection SignedWordRemainderZeroCases UIntForwardingFacts.
Module ReferenceREMWOverflowGuard.





Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem active_guard_minus_one:
 is_zero(Store.acc 22551%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 low 32(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=ones 32.
Proof.
 move=>Active.
 have EL:=NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.equation view 12 lo_module_0_stmt_43808 Logic.eq_refl Logic.eq_refl.
 have EC:=NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.equation view 13 lo_module_0_stmt_43809 Logic.eq_refl Logic.eq_refl.
 have EE:=NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.equation view 14 lo_module_0_stmt_43810 Logic.eq_refl Logic.eq_refl.
 have EG:=NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.equation view 15 lo_module_0_stmt_43811 Logic.eq_refl Logic.eq_refl.
 have[LT _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ EL Logic.eq_refl.
 change(TE.vtyp 22553%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in LT.
 have RT:=NutProof.ReferenceREMWActualTypes.ReferenceREMWActualTypes.type1 view 22552%num ltac:(cbn[NutProof.ReferenceREMWActualTypes.ReferenceREMWActualTypes.targets1 List.In];tauto).
 have[_ Guard]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ EG Logic.eq_refl.
 rewrite value_binary in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard.
 rewrite LT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Guard.
 cbn[LoFirrtl.ebinop_op]in Guard. rewrite !zext0 in Guard.
 change(Store.acc 22551%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc 22553%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22552%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Guard.
 rewrite UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB in Guard.
 have Conjunction:(head false(Store.acc 22553%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) &&head false(Store.acc 22552%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=true.
 { rewrite Guard in Active. case C:(head false(Store.acc 22553%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) &&head false(Store.acc 22552%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   rewrite C in Active. discriminate Active. }
 have/andP[_ RightOn]:=Conjunction.
 have[CT CV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ EC Logic.eq_refl.
 change(Store.acc 22554%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(ones 32))in CV.
 have Constant:Store.acc 22554%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=ones 32.
 { rewrite CV. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_ones 32). }
 have AT:=NutProof.ReferenceREMWActualTypes.ReferenceREMWActualTypes.type32 view 22555%num ltac:(cbn[NutProof.ReferenceREMWActualTypes.ReferenceREMWActualTypes.targets32 List.In];tauto).
 have[_ AV]:=ReferenceREMWOperands.ReferenceREMWOperands.actual_inputs view.
 have[_ Compare]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ EE Logic.eq_refl.
 rewrite value_binary in Compare. cbn[LoFirrtl.type_of_fexpr]in Compare.
 have CTyp:=NutProof.ReferenceREMWActualTypes.ReferenceREMWActualTypes.type32 view 22554%num ltac:(cbn[NutProof.ReferenceREMWActualTypes.ReferenceREMWActualTypes.targets32 List.In];tauto).
 rewrite AT CTyp !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Constant AV in Compare.
 change(Store.acc 22552%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(low 32(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(ones 32)))in Compare.
 cbn[LoFirrtl.binop_bcmp]in Compare. rewrite !size_low !size_ones ?maxnn ?subnn ?zext0 in Compare.
 change(Store.acc 22552%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::low 32(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))==ones 32])in Compare.
 rewrite UIntForwardingFacts.UIntForwardingFacts.fit_one_head in Compare.
 rewrite Compare in RightOn. cbn in RightOn. apply/eqP. exact RightOn.
Qed.
Theorem actual_value:
 Store.acc 22541%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.calculate(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 rewrite(ReferenceREMWActualSelection.ReferenceREMWActualSelection.actual_value view)/ReferenceREMWActualSelection.ReferenceREMWActualSelection.calculate /ReferenceREMWActualSelection.ReferenceREMWActualSelection.core.
 case Zero:(low 32(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))==zeros 32).
 - have Word:low 32(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 32 by apply/eqP;exact Zero.
   rewrite /NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.calculate Word SignedWordRemainderZeroCases.SignedWordRemainderZeroCases.divisor_zero.
   by rewrite (low_low _ (leqnn 32)).
 - case Guard:(is_zero(Store.acc 22551%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   have Minus:=active_guard_minus_one Guard.
   rewrite /NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.calculate Minus(SignedWordRemainderZeroCases.SignedWordRemainderZeroCases.divisor_minus_one _ (size_low 32 _)).
   by rewrite low_zeros.
Qed.
End Actual.
Print Assumptions active_guard_minus_one.
Print Assumptions actual_value.
End ReferenceREMWOverflowGuard.
