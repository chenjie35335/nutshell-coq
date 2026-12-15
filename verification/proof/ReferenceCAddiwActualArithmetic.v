From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceCAddiwActualBindings ReferenceRFIndexedRead ReferenceADDWActualArithmetic ReferenceBitwiseImmediatePaths Word32SignExtensionDirectCone Word32SignExtensionFacts.
Module ReferenceCAddiwActualArithmetic.







Definition calculate left right:=NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(LoFirrtl.addB_ext left right).
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id expression:
 List.In(@Snode VarOrder.T id expression)NutProof.ReferenceCAddiwActualBindings.ReferenceCAddiwActualBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)id expression.
Proof. move=>Member. exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view id expression(NutProof.ReferenceCAddiwActualBindings.ReferenceCAddiwActualBindings.pending _ Member)). Qed.
Theorem actual_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 23888%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate(Store.acc 23898%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have LT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 23898%num ltac:(vm_compute;tauto).
 have RT:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 23896%num Logic.eq_refl.
 have EL:=equation view 23897%num _ ltac:(unfold NutProof.ReferenceCAddiwActualBindings.ReferenceCAddiwActualBindings.statements;do 0 right;left;reflexivity).
 have[TL VL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TL,VL. rewrite LT in TL,VL. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VL.
 have EA:=equation view 23895%num _ ltac:(unfold NutProof.ReferenceCAddiwActualBindings.ReferenceCAddiwActualBindings.statements;do 1 right;left;reflexivity).
 have[TA VA]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EA Logic.eq_refl.
 rewrite value_binary in VA. cbn[LoFirrtl.type_of_fexpr]in TA,VA. rewrite TL RT in TA,VA. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VA.
 have ET:=equation view 23894%num _ ltac:(unfold NutProof.ReferenceCAddiwActualBindings.ReferenceCAddiwActualBindings.statements;do 2 right;left;reflexivity).
 have[TT VT]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ET Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,VT. rewrite TA in TT,VT.
 have SumWidth:size(Store.acc 23895%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=65 by rewrite VA NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 23894%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc 23895%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 23895%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in VT.
 rewrite SumWidth VA !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65))in VT.
 have EI:=equation view 23890%num _ ltac:(unfold NutProof.ReferenceCAddiwActualBindings.ReferenceCAddiwActualBindings.statements;do 3 right;left;reflexivity).
 have[TI VI]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EI Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TI.
 change(Store.acc 23890%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 23894%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in VI.
 have IW:size(Store.acc 23890%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite VI NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[TO Word]:=Word32SignExtensionDirectCone.Word32SignExtensionDirectCone.value choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)23890%num 23893%num 23892%num 23891%num 23889%num TI IW
 (equation view 23893%num _ ltac:(unfold NutProof.ReferenceCAddiwActualBindings.ReferenceCAddiwActualBindings.statements;do 4 right;left;reflexivity))
 (equation view 23892%num _ ltac:(unfold NutProof.ReferenceCAddiwActualBindings.ReferenceCAddiwActualBindings.statements;do 5 right;left;reflexivity))
 (equation view 23891%num _ ltac:(unfold NutProof.ReferenceCAddiwActualBindings.ReferenceCAddiwActualBindings.statements;do 6 right;left;reflexivity))
 (equation view 23889%num _ ltac:(unfold NutProof.ReferenceCAddiwActualBindings.ReferenceCAddiwActualBindings.statements;do 7 right;left;reflexivity)).
 have EO:=equation view 23888%num _ ltac:(unfold NutProof.ReferenceCAddiwActualBindings.ReferenceCAddiwActualBindings.statements;do 8 right;left;reflexivity).
 have[_ VO]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VO.
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 rewrite VO Word VI VT VL !Extract /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (leqnn 32))!(low_low _ (Logic.eq_refl true:32<=64)).
 rewrite -(NutProof.ReferenceADDWActualArithmetic.ReferenceADDWActualArithmetic.low32_add(low 64(Store.acc 23898%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (low_low _ (Logic.eq_refl true:32<=64))NutProof.ReferenceADDWActualArithmetic.ReferenceADDWActualArithmetic.low32_add.
 rewrite -(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.width(LoFirrtl.addB_ext(Store.acc 23898%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))low_size. reflexivity.
Qed.
Print Assumptions actual_value.
End ReferenceCAddiwActualArithmetic.
