From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTBranchTargetControl DUTBranchTakenArithmetic DUTBranchResolvedTarget JALRTargetSelectionBindings JumpALUInputTypes ReferenceImmediateMuxSemantics FetchSequentialPCStep ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module DUTCBranchTargetControl.








Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Ltac member:=apply NutProof.JALRTargetSelectionBindings.JALRTargetSelectionBindings.pending;cbn[NutProof.JALRTargetSelectionBindings.JALRTargetSelectionBindings.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem sequential_candidate:
 extract 1 0(Store.acc 41615%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= [::true;false] ->
 Store.acc 45757%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 39(LoFirrtl.addB_ext(Store.acc 41614%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 2 2)).
Proof.
 move=>Ordinary.
 have[T0 V0]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,67)45782%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 change(TE.vtyp 45782%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2)in T0.
 change(Store.acc 45782%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(extract 1 0(Store.acc 41615%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V0.
 rewrite Ordinary in V0. change(Store.acc 45782%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true;false])in V0.
 have[_ V1]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,68)45570%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in V1. cbn[LoFirrtl.type_of_fexpr]in V1. rewrite T0 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V0 in V1.
 change(Store.acc 45570%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V1.
 have PCType:=NutProof.JALRTargetSelectionBindings.JALRTargetSelectionBindings.frontier_type view 41614%num(Fuint 39)ltac:(cbn[NutProof.JALRTargetSelectionBindings.JALRTargetSelectionBindings.frontier List.In];tauto).
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,93)45762%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add.
 rewrite PCType in TA,Add. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Add.
 change(TE.vtyp 45762%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 40)in TA.
 have[TT Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,94)45760%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,Tail. rewrite TA in TT,Tail.
 change(TE.vtyp 45760%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39)in TT.
 have Width:size(Store.acc 45762%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 40 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 45760%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(low(size(Store.acc 45762%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 45762%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Tail.
 have Four:Store.acc 45760%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 39(LoFirrtl.addB_ext(Store.acc 41614%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 2 2)).
 { rewrite Tail Width Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 39))(low_low _ (erefl true:39<=40)). reflexivity. }
 have[TA2 _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,95)45761%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TA2. rewrite PCType in TA2.
 have[TT2 _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,96)45759%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT2. rewrite TA2 in TT2.
 change(TE.vtyp 45759%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39)in TT2.
 have Choice:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 45757%num 45570%num 45760%num 45759%num ltac:(member)TT TT2.
 by rewrite Choice V1 Four NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (leqnn 39)).
Qed.
Theorem resolved_target n:n<6 ->Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(NutProof.DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code n) ->
 extract 1 0(Store.acc 41615%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= [::true;false] ->
 Store.acc 41782%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 if NutProof.DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then
 low 39(LoFirrtl.addB_ext(Store.acc 41614%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41576%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))else
 low 39(LoFirrtl.addB_ext(Store.acc 41614%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 2 2)).
Proof.
 move=>Bound Function Ordinary.
 rewrite(NutProof.DUTBranchResolvedTarget.DUTBranchResolvedTarget.branch_target view n Bound Function)(DUTBranchTargetControl.DUTBranchTargetControl.actual_selector view n Bound Function).
 case:(NutProof.DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 by rewrite(sequential_candidate Ordinary)(low_low _ (leqnn 39)).
Qed.
End Actual.
Print Assumptions resolved_target.
End DUTCBranchTargetControl.
