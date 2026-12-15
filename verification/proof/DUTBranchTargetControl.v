From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTBranchTakenArithmetic DUTBranchResolvedTarget JALRTargetSelectionBindings JumpALUInputTypes ReferenceImmediateMuxSemantics FetchSequentialPCStep ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module DUTBranchTargetControl.








Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Ltac member:=apply NutProof.JALRTargetSelectionBindings.JALRTargetSelectionBindings.pending;cbn[NutProof.JALRTargetSelectionBindings.JALRTargetSelectionBindings.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_selector n:n<6 ->Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(NutProof.DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code n) ->
 Store.acc 45758%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~NutProof.DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 move=>Bound Function.
 have Taken:=NutProof.DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.actual_taken view n Bound Function.
 have[T0 V0]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,40)45808%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 change(TE.vtyp 45808%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T0.
 change(Store.acc 45808%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 3 3(Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V0.
 have Bit:extract 3 3(from_nat 7(NutProof.DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code n))=[::false].
 { destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity. }
 rewrite Function Bit in V0. change(Store.acc 45808%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in V0.
 have[T1 V1]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,41)45604%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 change(TE.vtyp 45604%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T1.
 rewrite value_binary in V1. cbn[LoFirrtl.type_of_fexpr]in V1. rewrite T0 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V0 in V1.
 change(Store.acc 45604%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V1.
 have[T2 V2]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,91)45763%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 change(TE.vtyp 45763%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T2.
 rewrite value_binary in V2. cbn[LoFirrtl.type_of_fexpr]in V2.
 have SourceType:=NutProof.DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.field view 45573%num(Fuint 1)ltac:(cbn[NutProof.DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.fields List.In];tauto).
 rewrite SourceType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Taken in V2.
 have NotTaken:Store.acc 45763%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~NutProof.DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))].
 { case:(NutProof.DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V2|-*;exact V2. }
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,92)45758%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite T2 T1 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NotTaken V1 in Value.
 case:(NutProof.DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Theorem sequential_candidate:
 extract 1 0(Store.acc 41615%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=ones 2 ->
 Store.acc 45757%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 39(LoFirrtl.addB_ext(Store.acc 41614%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4)).
Proof.
 move=>Ordinary.
 have[T0 V0]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,67)45782%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 change(TE.vtyp 45782%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2)in T0.
 change(Store.acc 45782%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(extract 1 0(Store.acc 41615%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V0.
 rewrite Ordinary in V0. change(Store.acc 45782%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=ones 2)in V0.
 have[_ V1]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,68)45570%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in V1. cbn[LoFirrtl.type_of_fexpr]in V1. rewrite T0 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V0 in V1.
 change(Store.acc 45570%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in V1.
 have PCType:=NutProof.JALRTargetSelectionBindings.JALRTargetSelectionBindings.frontier_type view 41614%num(Fuint 39)ltac:(cbn[NutProof.JALRTargetSelectionBindings.JALRTargetSelectionBindings.frontier List.In];tauto).
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,95)45761%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add.
 rewrite PCType in TA,Add. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Add.
 change(TE.vtyp 45761%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 40)in TA.
 have[TT Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,96)45759%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,Tail. rewrite TA in TT,Tail.
 change(TE.vtyp 45759%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39)in TT.
 have Width:size(Store.acc 45761%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 40 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 45759%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(low(size(Store.acc 45761%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 45761%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Tail.
 have Four:Store.acc 45759%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 39(LoFirrtl.addB_ext(Store.acc 41614%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4)).
 { rewrite Tail Width Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 39))(low_low _ (erefl true:39<=40)). reflexivity. }
 have[TA2 _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,93)45762%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TA2. rewrite PCType in TA2.
 have[TT2 _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,94)45760%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT2. rewrite TA2 in TT2.
 change(TE.vtyp 45760%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39)in TT2.
 have Choice:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 45757%num 45570%num 45760%num 45759%num ltac:(member)TT2 TT.
 by rewrite Choice V1 Four NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (leqnn 39)).
Qed.
Theorem resolved_target n:n<6 ->Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(NutProof.DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code n) ->
 extract 1 0(Store.acc 41615%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=ones 2 ->
 Store.acc 41782%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 if NutProof.DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then
 low 39(LoFirrtl.addB_ext(Store.acc 41614%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41576%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))else
 low 39(LoFirrtl.addB_ext(Store.acc 41614%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4)).
Proof.
 move=>Bound Function Ordinary.
 rewrite(NutProof.DUTBranchResolvedTarget.DUTBranchResolvedTarget.branch_target view n Bound Function)(actual_selector n Bound Function).
 case:(NutProof.DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 by rewrite(sequential_candidate Ordinary)(low_low _ (leqnn 39)).
Qed.
End Actual.
Print Assumptions resolved_target.
End DUTBranchTargetControl.
