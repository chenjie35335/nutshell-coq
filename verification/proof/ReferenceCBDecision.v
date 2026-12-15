From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ReferenceCBPrimeSource ReferenceImmediateMuxSemantics ReferenceComparisonArithmetic ReferenceRFIndexedRead.
Module ReferenceCBDecision.







Definition alias op:VarOrder.T:=match op with NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ=>26750%num|NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ=>26696%num end.
Definition condition op:VarOrder.T:=match op with NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ=>26748%num|NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ=>26694%num end.
Definition comparison op:=match op with NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ=>Beq|NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ=>Bneq end.
Definition taken op word:=match op with NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ=>is_zero word|NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ=> ~~is_zero word end.
Lemma wide_member op:NutProof.ReferenceCBPrimeSource.ReferenceCBPrimeSource.source op \in NutProof.ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.wide_targets=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma eq_zero64 word:size word= 64 ->LoFirrtl.binop_bcmp Beq word[::false]=[::is_zero word].
Proof. move=>Width. cbn[LoFirrtl.binop_bcmp]. rewrite Width /= ?subnn ?zext0.
 change([::word==zeros 64]=[::is_zero word]). have Zero:=is_zero_eq_zeros word. rewrite Width in Zero. by rewrite -Zero. Qed.
Lemma neq_zero64 word:size word= 64 ->LoFirrtl.binop_bcmp Bneq word[::false]=[::~~is_zero word].
Proof. move=>Width. cbn[LoFirrtl.binop_bcmp]. rewrite Width /= ?subnn ?zext0.
 change([::word!=zeros 64]=[::~~is_zero word]). have Zero:=is_zero_eq_zeros word. rewrite Width in Zero. by rewrite -Zero. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Definition register_value:=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(NutProof.ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(NutProof.ReferenceCBPrimeSource.ReferenceCBPrimeSource.prime_index(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Theorem actual_condition op:
 is_zero(Store.acc(NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(condition op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::taken op register_value].
Proof.
 move=>Active. have Operand:=NutProof.ReferenceCBPrimeSource.ReferenceCBPrimeSource.actual_operand view op Active.
 have Width:size(Store.acc(NutProof.ReferenceCBPrimeSource.ReferenceCBPrimeSource.source op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 by rewrite Operand NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have TS:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view(NutProof.ReferenceCBPrimeSource.ReferenceCBPrimeSource.source op)(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _(wide_member op)).
 have[TA Alias]:=ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(alias op)(NutProof.ReferenceCBPrimeSource.ReferenceCBPrimeSource.source op)
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(match op with NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ=>(308,20)|NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ=>(308,70)end)(alias op)(@Eref VarOrder.T(NutProof.ReferenceCBPrimeSource.ReferenceCBPrimeSource.source op))ltac:(destruct op;reflexivity)ltac:(destruct op;reflexivity))TS.
 rewrite -(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low 64 _) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width)in Alias.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(match op with NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ=>(308,21)|NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ=>(308,71)end)(condition op)(@Eprim_binop VarOrder.T(Bcomp(comparison op))(@Eref VarOrder.T(alias op))(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(destruct op;reflexivity)ltac:(destruct op;reflexivity))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite TA NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Alias in Value.
 destruct op.
 - change(Store.acc(condition NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(Store.acc(NutProof.ReferenceCBPrimeSource.ReferenceCBPrimeSource.source NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))[::false]))in Value.
   rewrite(eq_zero64 _ Width)Operand in Value.
   change(Store.acc 26748%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::is_zero register_value])in Value.
   change(Store.acc 26748%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_zero register_value]).
   by case:(is_zero register_value)in Value|-*.
 - change(Store.acc(condition NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(Store.acc(NutProof.ReferenceCBPrimeSource.ReferenceCBPrimeSource.source NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))[::false]))in Value.
   rewrite(neq_zero64 _ Width)Operand in Value.
   change(Store.acc 26694%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::~~is_zero register_value])in Value.
   change(Store.acc 26694%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~is_zero register_value]).
   by case:(is_zero register_value)in Value|-*.
Qed.
End Actual.
Print Assumptions actual_condition.
End ReferenceCBDecision.
