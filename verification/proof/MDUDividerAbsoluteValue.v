From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require MDUDividerCaptureFields MDUDividerPortBindings ParameterizedRFTransitionCone.
Module MDUDividerAbsoluteValue.
Module C:=MDUDividerCaptureFields.MDUDividerCaptureFields.
Module B:=MDUDividerCaptureBindings.MDUDividerCaptureBindings.
Module PB:=MDUDividerPortBindings.MDUDividerPortBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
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
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma divisor_port_type:TE.vtyp 44388%num(V.view_types view)=Fuint 64.
Proof. apply C.field_type. cbn[C.fields List.In];tauto. Qed.
Theorem divisor_port_width:size(Store.acc 44388%num(L.lane_store view))= 64.
Proof.
 rewrite(L.lane_reference_connection view 44388%num 44387%num 64 ltac:(apply PB.pending;cbn[PB.statements List.In];tauto)divisor_port_type)P.fit_uint_low size_low. reflexivity.
Qed.
Theorem negated_value:
 TE.vtyp 44881%num(V.view_types view)=Fuint 65 /\
 Store.acc 44881%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)
 (LoFirrtl.subB_ext(zeros 1)(Store.acc 44388%num(L.lane_store view))).
Proof.
 have[Typ Value]:=P.node_legacy choices phase[::]_ _ _ _
 (C.equation view 44881%num(@Eprim_binop VarOrder.T Bsub(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 44388%num))ltac:(cbn[B.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Typ,Value.
 rewrite divisor_port_type in Typ,Value. rewrite P.value_literal P.value_ref in Value.
 exact(conj Typ Value).
Qed.
Theorem tail_value:
 TE.vtyp 44880%num(V.view_types view)=Fuint 64 /\
 Store.acc 44880%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low 64(Store.acc 44881%num(L.lane_store view))).
Proof.
 have[Typ Value]:=P.node_legacy choices phase[::]_ _ _ _
 (C.equation view 44880%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 44881%num))ltac:(cbn[B.statements List.In];tauto))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Typ,Value. rewrite(proj1 negated_value)in Typ,Value.
 change(Store.acc 44880%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc 44881%num(L.lane_store view))-1)(Store.acc 44881%num(L.lane_store view))))in Value.
 have Width:size(Store.acc 44881%num(L.lane_store view))= 65 by rewrite(proj2 negated_value)P.fit_uint_low size_low.
 rewrite Width in Value. exact(conj Typ Value).
Qed.
Theorem absolute_value:
 Store.acc 44874%num(L.lane_store view)=
 if is_zero(Store.acc 44878%num(L.lane_store view))then Store.acc 44388%num(L.lane_store view)
 else negB(Store.acc 44388%num(L.lane_store view)).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _
 (C.equation view 44874%num(@Emux VarOrder.T(@Eref VarOrder.T 44878%num)(@Eref VarOrder.T 44880%num)(@Eref VarOrder.T 44388%num))ltac:(cbn[B.statements List.In];tauto))Logic.eq_refl.
 rewrite P.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(proj1 tail_value)divisor_port_type !P.value_ref in Value.
 change(Store.acc 44874%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)
 (if ~~is_zero(Store.acc 44878%num(L.lane_store view))then zext 0(Store.acc 44880%num(L.lane_store view))else zext 0(Store.acc 44388%num(L.lane_store view))))in Value.
 rewrite !zext0 in Value. rewrite Value.
 case(is_zero(Store.acc 44878%num(L.lane_store view))).
 - exact(P.fit_at_width 64 _ divisor_port_width).
 - rewrite(proj2 tail_value)(proj2 negated_value)!P.fit_uint_low
   !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65)). exact(extended_negate _ divisor_port_width).
Qed.
Theorem absolute_width:size(Store.acc 44874%num(L.lane_store view))= 64.
Proof. rewrite absolute_value. case(is_zero(Store.acc 44878%num(L.lane_store view)));first exact divisor_port_width. by rewrite size_negB divisor_port_width. Qed.
Theorem absolute_zero:
 Store.acc 44874%num(L.lane_store view)=zeros 64 <->Store.acc 44388%num(L.lane_store view)=zeros 64.
Proof.
 rewrite absolute_value. case(is_zero(Store.acc 44878%num(L.lane_store view)));first tauto.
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
