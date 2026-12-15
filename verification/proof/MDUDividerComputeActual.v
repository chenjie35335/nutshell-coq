From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require MDUDividerDivisorWidth MDUDividerDatapathActual NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes.
Module MDUDividerComputeActual.





Definition divisor_type_checked:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
 Some table=>TE.find 44501%num table==Some(Fuint 64)|None=>false end.
Lemma divisor_type_certificate:divisor_type_checked=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma divisor_type:TE.vtyp 44501%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Checked:=divisor_type_certificate. unfold divisor_type_checked in Checked. rewrite Run in Checked.
 move/eqP:Checked=>Checked.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run 44501%num(Fuint 64)Checked).
Qed.
Theorem enough_value:
 size(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 ->
 Store.acc 44545%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 [::leB(zext 1(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 move=>DivisorWidth.
 have[HighType _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.equation view 44521%num(@Eprim_unop VarOrder.T(Uextr 128 64)(@Eref VarOrder.T 44507%num))ltac:(cbn[NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 change(TE.vtyp 44521%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65)in HighType.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.equation view 44545%num(@Eprim_binop VarOrder.T(Bcomp Bgeq)(@Eref VarOrder.T 44521%num)(@Eref VarOrder.T 44501%num))ltac:(cbn[NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite HighType divisor_type !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 have HighWidth:size(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 65 by rewrite(proj1(NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.shift_parts view))size_extract.
 cbn[LoFirrtl.ebinop_op LoFirrtl.binop_bcmp]in Value.
 rewrite HighWidth DivisorWidth !zext0 in Value.
 change(Store.acc 44545%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::leB(zext 1(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))])in Value.
 have Fit:forall bit,LoCircuit.LoCircuit.fit(Fuint 1)[::bit]=[::bit]by move=>bit;destruct bit;reflexivity.
 by rewrite Fit in Value.
Qed.
End Actual.
Theorem history_enough choices k states tokens stores previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 Store.acc 44545%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 [::leB(zext 1(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 move=>History. exact(enough_value view(MDUDividerDivisorWidth.MDUDividerDivisorWidth.history_width choices k states tokens stores History previous inputs view)).
Qed.
Print Assumptions history_enough.
Print Assumptions enough_value.
End MDUDividerComputeActual.
