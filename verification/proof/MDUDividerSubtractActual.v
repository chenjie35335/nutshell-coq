From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require MDUDividerComputeActual MDUDividerBitvectorIteration.
Module MDUDividerSubtractActual.






Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma high_type:TE.vtyp 44521%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65.
Proof.
 have[Typ _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.equation view 44521%num(@Eprim_unop VarOrder.T(Uextr 128 64)(@Eref VarOrder.T 44507%num))ltac:(cbn[NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 exact Typ.
Qed.
Theorem difference_value:
 TE.vtyp 44550%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 66 /\
 Store.acc 44550%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 66)
 (LoFirrtl.subB_ext(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[Typ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.equation view 44550%num(@Eprim_binop VarOrder.T Bsub(@Eref VarOrder.T 44521%num)(@Eref VarOrder.T 44501%num))ltac:(cbn[NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Typ,Value.
 rewrite high_type(NutProof.MDUDividerComputeActual.MDUDividerComputeActual.divisor_type view)in Typ,Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. exact(conj Typ Value).
Qed.
Theorem tail_value:
 TE.vtyp 44549%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65 /\
 Store.acc 44549%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(low 65(Store.acc 44550%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[Typ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.equation view 44549%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 44550%num))ltac:(cbn[NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Typ,Value. rewrite(proj1 difference_value)in Typ,Value.
 change(Store.acc 44549%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(low(size(Store.acc 44550%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 44550%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 have Width:size(Store.acc 44550%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 66 by rewrite(proj2 difference_value)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite Width in Value. exact(conj Typ Value).
Qed.
Theorem difference_low:
 low 64(Store.acc 44549%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=
 low 64(LoFirrtl.subB_ext(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 rewrite(proj2 tail_value)(proj2 difference_value)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 by rewrite !(low_low _ (Logic.eq_refl true:64<=65))(low_low _ (Logic.eq_refl true:64<=66)).
Qed.
Theorem selected_low:
 low 64(Store.acc 44548%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=
 low 64(if is_zero(Store.acc 44545%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)
 else LoFirrtl.subB_ext(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.equation view 44548%num(@Emux VarOrder.T(@Eref VarOrder.T 44545%num)(@Eref VarOrder.T 44549%num)(@Eref VarOrder.T 44521%num))ltac:(cbn[NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(proj1 tail_value)high_type !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 change(Store.acc 44548%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)
 (if ~~is_zero(Store.acc 44545%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zext 0(Store.acc 44549%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))else zext 0(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 rewrite !zext0 in Value.
 rewrite Value NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:64<=65)).
 case(is_zero(Store.acc 44545%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity. exact difference_low.
Qed.
Theorem remainder_low:
 Store.acc 44547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 low 64(if is_zero(Store.acc 44545%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)
 else LoFirrtl.subB_ext(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 rewrite(NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.extract_value view 44547%num 44548%num 63 0 ltac:(cbn[NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto)).
 have Extract:forall word,extract 63 0 word=low 64 word.
 { move=>word. change(high 64(low 64 word)=low 64 word).
   rewrite -{1}(size_low 64 word)high_size. reflexivity. }
 rewrite Extract. exact selected_low.
Qed.
Theorem concat_value:
 TE.vtyp 44546%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 128 /\
 Store.acc 44546%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 128)
 (Store.acc 44518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)++Store.acc 44547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[LowType _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.equation view 44518%num(@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T 44507%num))ltac:(cbn[NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 have[ReducedType _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.equation view 44547%num(@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T 44548%num))ltac:(cbn[NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 change(TE.vtyp 44518%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in LowType.
 change(TE.vtyp 44547%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in ReducedType.
 have[Typ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.equation view 44546%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 44547%num)(@Eref VarOrder.T 44518%num))ltac:(cbn[NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Typ,Value.
 rewrite LowType ReducedType in Typ,Value. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. exact(conj Typ Value).
Qed.
Theorem raw_compute_value:
 Store.acc 44540%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)
 (Store.acc 44545%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)++Store.acc 44546%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[GuardType _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.equation view 44545%num(@Eprim_binop VarOrder.T(Bcomp Bgeq)(@Eref VarOrder.T 44521%num)(@Eref VarOrder.T 44501%num))ltac:(cbn[NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 change(TE.vtyp 44545%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in GuardType.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.equation view 44540%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 44546%num)(@Eref VarOrder.T 44545%num))ltac:(cbn[NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite GuardType(proj1 concat_value)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. exact Value.
Qed.
End Actual.
Theorem history_compute_word choices k states tokens stores previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 Store.acc 44540%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.compute_word 64
 (Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 44518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
 (zext 1(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>History.
 have DivisorWidth:=MDUDividerDivisorWidth.MDUDividerDivisorWidth.history_width choices k states tokens stores History previous inputs view.
 have HighWidth:size(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 65 by rewrite(proj1(NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.shift_parts view))size_extract.
 have LowWidth:size(Store.acc 44518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 by rewrite(proj2(NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.shift_parts view))size_extract.
 have ReducedWidth:size(Store.acc 44547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 by rewrite(remainder_low view)size_low.
 have ConcatWidth:size(Store.acc 44518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)++Store.acc 44547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 128 by rewrite size_cat LowWidth ReducedWidth.
 rewrite(raw_compute_value view)(proj2(concat_value view))(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 128 _ ConcatWidth)
 (NutProof.MDUDividerComputeActual.MDUDividerComputeActual.history_enough choices k states tokens stores previous inputs view History)(remainder_low view)
 (NutProof.MDUDividerComputeActual.MDUDividerComputeActual.history_enough choices k states tokens stores previous inputs view History).
 unfold MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.compute_word,
 MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.reduced_word.
 case(leB(zext 1(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - change(LoCircuit.LoCircuit.fit(Fuint 129)([::true]++Store.acc 44518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)++low 64(LoFirrtl.subB_ext(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))=
 [::true]++Store.acc 44518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)++low 64(subB(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(zext 1(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))).
   rewrite(MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.extended_low_subtract _ _ HighWidth DivisorWidth).
   apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat size_cat LowWidth size_low.
 - change(LoCircuit.LoCircuit.fit(Fuint 129)([::false]++Store.acc 44518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)++low 64(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=
 [::false]++Store.acc 44518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)++low 64(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
   apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat size_cat LowWidth size_low.
Qed.
Print Assumptions history_compute_word.
Print Assumptions raw_compute_value.
Print Assumptions concat_value.
Print Assumptions selected_low.
Print Assumptions remainder_low.
Print Assumptions difference_value.
Print Assumptions tail_value.
Print Assumptions difference_low.
End MDUDividerSubtractActual.
