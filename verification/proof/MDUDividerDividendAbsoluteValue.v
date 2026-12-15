From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require MDUDividerAbsoluteValue MDUDividerCaptureFields MDUDividerPortBindings ParameterizedRFTransitionCone.
Module MDUDividerDividendAbsoluteValue.






Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma dividend_port_type:TE.vtyp 44390%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. apply NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.field_type. cbn[NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto. Qed.
Theorem dividend_port_width:size(Store.acc 44390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64.
Proof.
 rewrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44390%num 44389%num 64 ltac:(apply NutProof.MDUDividerPortBindings.MDUDividerPortBindings.pending;cbn[NutProof.MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)dividend_port_type)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Theorem negated_value:
 TE.vtyp 44884%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65 /\
 Store.acc 44884%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)
 (LoFirrtl.subB_ext(zeros 1)(Store.acc 44390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[Typ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.equation view 44884%num(@Eprim_binop VarOrder.T Bsub(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 44390%num))ltac:(cbn[NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Typ,Value.
 rewrite dividend_port_type in Typ,Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 exact(conj Typ Value).
Qed.
Theorem tail_value:
 TE.vtyp 44883%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc 44883%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low 64(Store.acc 44884%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[Typ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.equation view 44883%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 44884%num))ltac:(cbn[NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Typ,Value. rewrite(proj1 negated_value)in Typ,Value.
 change(Store.acc 44883%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc 44884%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 44884%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 have Width:size(Store.acc 44884%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 65 by rewrite(proj2 negated_value)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite Width in Value. exact(conj Typ Value).
Qed.
Theorem absolute_value:
 Store.acc 44873%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 if is_zero(Store.acc 44879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 44390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)
 else negB(Store.acc 44390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.equation view 44873%num(@Emux VarOrder.T(@Eref VarOrder.T 44879%num)(@Eref VarOrder.T 44883%num)(@Eref VarOrder.T 44390%num))ltac:(cbn[NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(proj1 tail_value)dividend_port_type !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 change(Store.acc 44873%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)
 (if ~~is_zero(Store.acc 44879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zext 0(Store.acc 44883%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))else zext 0(Store.acc 44390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 rewrite !zext0 in Value. rewrite Value.
 case(is_zero(Store.acc 44879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - exact(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ dividend_port_width).
 - rewrite(proj2 tail_value)(proj2 negated_value)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
   !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65)). exact(MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.extended_negate _ dividend_port_width).
Qed.
Theorem absolute_width:size(Store.acc 44873%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64.
Proof. rewrite absolute_value. case(is_zero(Store.acc 44879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));first exact dividend_port_width. by rewrite size_negB dividend_port_width. Qed.
Theorem absolute_zero:
 Store.acc 44873%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 <->Store.acc 44390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 rewrite absolute_value. case(is_zero(Store.acc 44879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));first tauto.
 split.
 - move=>Zero. have Same:=f_equal negB Zero.
   by rewrite negB_involutive(elimT eqP(negB_zeros 64))in Same.
 - move=>Zero. by rewrite Zero(elimT eqP(negB_zeros 64)).
Qed.
Theorem absolute_type:TE.vtyp 44873%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 have[Typ _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.equation view 44873%num(@Emux VarOrder.T(@Eref VarOrder.T 44879%num)(@Eref VarOrder.T 44883%num)(@Eref VarOrder.T 44390%num))ltac:(cbn[NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Typ. rewrite(proj1 tail_value)dividend_port_type in Typ. exact Typ.
Qed.
Theorem twice_value:
 Store.acc 44872%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]++Store.acc 44873%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.equation view 44872%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 44873%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(cbn[NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite absolute_type NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. rewrite Value.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat absolute_width.
Qed.
Theorem twice_width:size(Store.acc 44872%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 65.
Proof. by rewrite twice_value size_cat absolute_width. Qed.
Theorem twice_integer:
 to_Zpos(Store.acc 44872%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=(2*to_Zpos(Store.acc 44873%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))%Z.
Proof. rewrite twice_value to_Zpos_cat. change((0+to_Zpos(Store.acc 44873%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))*2)%Z=(2*to_Zpos(Store.acc 44873%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))%Z). ring. Qed.
End Actual.

Print Assumptions twice_value.
Print Assumptions twice_integer.
Print Assumptions absolute_value.
Print Assumptions absolute_zero.
End MDUDividerDividendAbsoluteValue.
