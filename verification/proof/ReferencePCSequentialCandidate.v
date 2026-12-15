From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferencePCSequentialBindings ReferenceArchitecturalPCBindings ReferenceComparisonArithmetic RFWriteCone.
Module ReferencePCSequentialCandidate.





Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Ltac member:=apply NutProof.ReferencePCSequentialBindings.ReferencePCSequentialBindings.statement_pending;cbn[NutProof.ReferencePCSequentialBindings.ReferencePCSequentialBindings.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_increment:
 Store.acc 15243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 if is_zero(Store.acc 15244%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 3 2 else from_nat 3 4.
Proof.
 have N:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 15243%num(@Emux VarOrder.T(@Eref VarOrder.T 15244%num)(@Econst VarOrder.T(Fuint 3)[::false;false;true])(@Econst VarOrder.T(Fuint 2)[::false;true]))ltac:(member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 case E:(is_zero(Store.acc 15244%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value |- *;exact Value.
Qed.
Theorem actual_sequential_candidate:
 Store.acc 15240%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 64(LoFirrtl.addB_ext
 (Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
 (if is_zero(Store.acc 15244%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 3 2 else from_nat 3 4)).
Proof.
 have TW:TE.vtyp 9700%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.field_type. cbn[NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.typed_fields List.In];tauto. }
 have Alias:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14718%num(@Eref VarOrder.T 9700%num)ltac:(apply NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.statement_pending;cbn[NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.statements List.In];tauto).
 have[TP _]:=ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)14718%num 9700%num Alias TW.
 have[TI _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 15243%num(@Emux VarOrder.T(@Eref VarOrder.T 15244%num)(@Econst VarOrder.T(Fuint 3)[::false;false;true])(@Econst VarOrder.T(Fuint 2)[::false;true]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TI.
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 15242%num(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 14718%num)(@Eref VarOrder.T 15243%num))ltac:(member))Logic.eq_refl.
 rewrite value_binary in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add.
 rewrite TP TI in TA,Add. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Add.
 have[_ Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 15240%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 15242%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Tail. rewrite TA in Tail.
 have Size:size(Store.acc 15242%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=65 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 15240%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc 15242%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 15242%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Tail.
 rewrite Tail Size Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65)) actual_increment.
 reflexivity.
Qed.
End Actual.
Print Assumptions actual_increment.
Print Assumptions actual_sequential_candidate.
End ReferencePCSequentialCandidate.
