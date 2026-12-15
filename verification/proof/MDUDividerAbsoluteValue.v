From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require MDUDividerCaptureFields MDUDividerPortBindings ParameterizedRFTransitionCone.
Module MDUDividerAbsoluteValue.






Lemma extended_negate word:
 size word= 64 ->low 64(LoFirrtl.subB_ext(zeros 1)word)=negB word.
Proof.
 move=>Width. rewrite /LoFirrtl.subB_ext size_zeros Width.
 change(low 64(subB(zext 64(zeros 1))(zext 1 word))=negB word).
 have LBound:64<=size(zext 64(zeros 1))by rewrite size_zext size_zeros.
 have RBound:64<=size(zext 1 word)by rewrite size_zext Width.
 rewrite(low_subB LBound RBound)zext_zero low_zeros.
 have Keep:low 64(zext 1 word)=word by rewrite -Width low_zext.
 by rewrite Keep -{1}Width sub0B.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma divisor_port_type:TE.vtyp 44388%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. apply NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.field_type. cbn[NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto. Qed.
Theorem divisor_port_width:size(Store.acc 44388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64.
Proof.
 rewrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44388%num 44387%num 64 ltac:(apply NutProof.MDUDividerPortBindings.MDUDividerPortBindings.pending;cbn[NutProof.MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)divisor_port_type)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Theorem negated_value:
 TE.vtyp 44881%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65 /\
 Store.acc 44881%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)
 (LoFirrtl.subB_ext(zeros 1)(Store.acc 44388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[Typ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.equation view 44881%num(@Eprim_binop VarOrder.T Bsub(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 44388%num))ltac:(cbn[NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Typ,Value.
 rewrite divisor_port_type in Typ,Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 exact(conj Typ Value).
Qed.
Theorem tail_value:
 TE.vtyp 44880%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc 44880%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low 64(Store.acc 44881%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[Typ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.equation view 44880%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 44881%num))ltac:(cbn[NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Typ,Value. rewrite(proj1 negated_value)in Typ,Value.
 change(Store.acc 44880%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc 44881%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 44881%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 have Width:size(Store.acc 44881%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 65 by rewrite(proj2 negated_value)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite Width in Value. exact(conj Typ Value).
Qed.
Theorem absolute_value:
 Store.acc 44874%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 if is_zero(Store.acc 44878%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 44388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)
 else negB(Store.acc 44388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.equation view 44874%num(@Emux VarOrder.T(@Eref VarOrder.T 44878%num)(@Eref VarOrder.T 44880%num)(@Eref VarOrder.T 44388%num))ltac:(cbn[NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(proj1 tail_value)divisor_port_type !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 change(Store.acc 44874%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)
 (if ~~is_zero(Store.acc 44878%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zext 0(Store.acc 44880%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))else zext 0(Store.acc 44388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 rewrite !zext0 in Value. rewrite Value.
 case(is_zero(Store.acc 44878%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - exact(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ divisor_port_width).
 - rewrite(proj2 tail_value)(proj2 negated_value)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
   !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65)). exact(extended_negate _ divisor_port_width).
Qed.
Theorem absolute_width:size(Store.acc 44874%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64.
Proof. rewrite absolute_value. case(is_zero(Store.acc 44878%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));first exact divisor_port_width. by rewrite size_negB divisor_port_width. Qed.
Theorem absolute_zero:
 Store.acc 44874%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 <->Store.acc 44388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 rewrite absolute_value. case(is_zero(Store.acc 44878%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));first tauto.
 split.
 - move=>Zero. have Same:=f_equal negB Zero.
   by rewrite negB_involutive(elimT eqP(negB_zeros 64))in Same.
 - move=>Zero. by rewrite Zero(elimT eqP(negB_zeros 64)).
Qed.
End Actual.
Print Assumptions extended_negate.
Print Assumptions absolute_value.
Print Assumptions absolute_zero.
End MDUDividerAbsoluteValue.
