From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceJALRGuardExclusion ReferenceJALRInstructionFields ReferenceBitwiseImmediatePaths ReferenceBitwiseImmediateI ReferenceImmediateMuxSemantics.
From NutProof Require ReferenceBranchGuardExclusion ReferenceBranchInstructionFields ReferenceBranchSelection.

From NutProof Require ReferenceBranchPayloadBindings ReferenceRFStandardSourceLeaves.

Module ReferenceBranchPayloadSlices.









Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac field:=apply NutProof.ReferenceBranchPayloadBindings.ReferenceBranchPayloadBindings.field_type;cbn[NutProof.ReferenceBranchPayloadBindings.ReferenceBranchPayloadBindings.fields List.In];tauto.
Lemma value_39565:Store.acc 39565%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 39603%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,93)39565%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39603:TE.vtyp 39603%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 by field.
 rewrite T39603 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma value_39603:Store.acc 39603%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)((if is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 4 else Store.acc 39604%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,92)39603%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39604:TE.vtyp 39604%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 by field.
 rewrite T39604 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39604:Store.acc 39604%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)((if is_zero(Store.acc 32743%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39605%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39606%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,91)39604%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39605:TE.vtyp 39605%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 by field.
 rewrite T39605 in Value.
 have T39606:TE.vtyp 39606%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 by field.
 rewrite T39606 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32743%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39605:Store.acc 39605%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)((if is_zero(Store.acc 32768%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39607%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39608%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,90)39605%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39607:TE.vtyp 39607%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 by field.
 rewrite T39607 in Value.
 have T39608:TE.vtyp 39608%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 by field.
 rewrite T39608 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32768%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39607:Store.acc 39607%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)((if is_zero(Store.acc 32793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39609%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39610%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,89)39607%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39609:TE.vtyp 39609%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 by field.
 rewrite T39609 in Value.
 have T39610:TE.vtyp 39610%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 by field.
 rewrite T39610 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39609:Store.acc 39609%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)((if is_zero(Store.acc 32818%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39611%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39612%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,88)39609%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39611:TE.vtyp 39611%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 by field.
 rewrite T39611 in Value.
 have T39612:TE.vtyp 39612%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 by field.
 rewrite T39612 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32818%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39611:Store.acc 39611%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)((if is_zero(Store.acc 32843%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39613%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39614%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,87)39611%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39613:TE.vtyp 39613%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 by field.
 rewrite T39613 in Value.
 have T39614:TE.vtyp 39614%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 by field.
 rewrite T39614 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32843%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39613:Store.acc 39613%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)((if is_zero(Store.acc 32868%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 4 else Store.acc 39615%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,86)39613%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39615:TE.vtyp 39615%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 by field.
 rewrite T39615 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32868%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma extract_39615:Store.acc 39615%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 8(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39615%num 39616%num 11 8(195,85)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39616%num 32890%num 11 0(195,47)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32890%num 39658%num 14 0(195,46)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39658%num 36458%num 19 0(188,118)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36458%num 39636%num 24 0(188,117)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39636%num 14936%num 30 0(188,116)Logic.eq_refl Logic.eq_refl).
 rewrite !NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 12 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 15 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 20 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 25 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 31 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39614:Store.acc 39614%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 8(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39614%num 39617%num 11 8(195,84)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39617%num 32865%num 11 0(195,43)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32865%num 39659%num 14 0(195,42)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39659%num 36459%num 19 0(188,112)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36459%num 39637%num 24 0(188,111)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39637%num 14936%num 30 0(188,110)Logic.eq_refl Logic.eq_refl).
 rewrite !NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 12 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 15 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 20 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 25 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 31 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39612:Store.acc 39612%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 8(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39612%num 39618%num 11 8(195,83)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39618%num 32840%num 11 0(195,39)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32840%num 39660%num 14 0(195,38)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39660%num 36460%num 19 0(188,106)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36460%num 39638%num 24 0(188,105)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39638%num 14936%num 30 0(188,104)Logic.eq_refl Logic.eq_refl).
 rewrite !NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 12 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 15 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 20 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 25 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 31 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39608:Store.acc 39608%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 8(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39608%num 39620%num 11 8(195,81)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39620%num 32790%num 11 0(195,31)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32790%num 39662%num 14 0(195,30)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39662%num 36462%num 19 0(188,94)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36462%num 39640%num 24 0(188,93)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39640%num 14936%num 30 0(188,92)Logic.eq_refl Logic.eq_refl).
 rewrite !NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 12 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 15 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 20 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 25 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 31 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39610:Store.acc 39610%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 8(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39610%num 39619%num 11 8(195,82)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39619%num 32815%num 11 0(195,35)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32815%num 39661%num 14 0(195,34)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39661%num 36461%num 19 0(188,100)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36461%num 39639%num 24 0(188,99)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39639%num 14936%num 30 0(188,98)Logic.eq_refl Logic.eq_refl).
 rewrite !NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 12 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 15 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 20 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 25 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 31 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39606:Store.acc 39606%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 8(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39606%num 39621%num 11 8(195,80)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39621%num 32765%num 11 0(195,27)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32765%num 39663%num 14 0(195,26)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39663%num 36463%num 19 0(188,88)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36463%num 39641%num 24 0(188,87)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39641%num 14936%num 30 0(188,86)Logic.eq_refl Logic.eq_refl).
 rewrite !NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 12 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 15 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 20 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 25 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 8 31 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma selected_39565_0:is_zero(Store.acc 32868%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39565%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 8(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 0 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 have Z32843:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39565 value_39603 value_39604 value_39605 value_39607 value_39609 value_39611 value_39613 Valid Active Z32743 Z32768 Z32793 Z32818 Z32843 extract_39615 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39565_1:is_zero(Store.acc 32843%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39565%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 8(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 1 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39565 value_39603 value_39604 value_39605 value_39607 value_39609 value_39611 Valid Active Z32743 Z32768 Z32793 Z32818 extract_39614 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39565_2:is_zero(Store.acc 32818%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39565%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 8(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 2 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 2 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 2 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 2 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39565 value_39603 value_39604 value_39605 value_39607 value_39609 Valid Active Z32743 Z32768 Z32793 extract_39612 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39565_3:is_zero(Store.acc 32768%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39565%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 8(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 3 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 3 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39565 value_39603 value_39604 value_39605 Valid Active Z32743 extract_39608 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39565_4:is_zero(Store.acc 32793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39565%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 8(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 4 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 4 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 4 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39565 value_39603 value_39604 value_39605 value_39607 Valid Active Z32743 Z32768 extract_39610 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39565_5:is_zero(Store.acc 32743%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39565%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 8(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 5 Logic.eq_refl Active.
 rewrite value_39565 value_39603 value_39604 Valid Active  extract_39606 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Theorem selected_39565 n:n<6 ->is_zero(Store.acc(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.guard n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39565%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 8(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound.
 - exact selected_39565_0.
 - exact selected_39565_1.
 - exact selected_39565_2.
 - exact selected_39565_3.
 - exact selected_39565_4.
 - exact selected_39565_5.
Qed.
Lemma value_39566:Store.acc 39566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 6)(Store.acc 39623%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,78)39566%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39623:TE.vtyp 39623%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6 by field.
 rewrite T39623 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma value_39623:Store.acc 39623%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 6)((if is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 6 else Store.acc 39624%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,77)39623%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39624:TE.vtyp 39624%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6 by field.
 rewrite T39624 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39624:Store.acc 39624%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 6)((if is_zero(Store.acc 32743%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39625%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39626%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,76)39624%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39625:TE.vtyp 39625%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6 by field.
 rewrite T39625 in Value.
 have T39626:TE.vtyp 39626%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6 by field.
 rewrite T39626 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32743%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39625:Store.acc 39625%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 6)((if is_zero(Store.acc 32768%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39627%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39628%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,75)39625%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39627:TE.vtyp 39627%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6 by field.
 rewrite T39627 in Value.
 have T39628:TE.vtyp 39628%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6 by field.
 rewrite T39628 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32768%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39627:Store.acc 39627%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 6)((if is_zero(Store.acc 32793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39629%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39630%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,74)39627%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39629:TE.vtyp 39629%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6 by field.
 rewrite T39629 in Value.
 have T39630:TE.vtyp 39630%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6 by field.
 rewrite T39630 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39629:Store.acc 39629%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 6)((if is_zero(Store.acc 32818%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39631%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39632%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,73)39629%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39631:TE.vtyp 39631%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6 by field.
 rewrite T39631 in Value.
 have T39632:TE.vtyp 39632%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6 by field.
 rewrite T39632 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32818%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39631:Store.acc 39631%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 6)((if is_zero(Store.acc 32843%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39633%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39634%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,72)39631%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39633:TE.vtyp 39633%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6 by field.
 rewrite T39633 in Value.
 have T39634:TE.vtyp 39634%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6 by field.
 rewrite T39634 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32843%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39633:Store.acc 39633%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 6)((if is_zero(Store.acc 32868%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 6 else Store.acc 39635%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,71)39633%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39635:TE.vtyp 39635%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6 by field.
 rewrite T39635 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32868%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma extract_39635:Store.acc 39635%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 30 25(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39635%num 39636%num 30 25(195,70)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39636%num 14936%num 30 0(188,116)Logic.eq_refl Logic.eq_refl).
 rewrite !NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 30 25 31 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39634:Store.acc 39634%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 30 25(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39634%num 39637%num 30 25(195,69)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39637%num 14936%num 30 0(188,110)Logic.eq_refl Logic.eq_refl).
 rewrite !NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 30 25 31 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39632:Store.acc 39632%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 30 25(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39632%num 39638%num 30 25(195,68)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39638%num 14936%num 30 0(188,104)Logic.eq_refl Logic.eq_refl).
 rewrite !NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 30 25 31 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39628:Store.acc 39628%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 30 25(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39628%num 39640%num 30 25(195,66)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39640%num 14936%num 30 0(188,92)Logic.eq_refl Logic.eq_refl).
 rewrite !NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 30 25 31 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39630:Store.acc 39630%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 30 25(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39630%num 39639%num 30 25(195,67)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39639%num 14936%num 30 0(188,98)Logic.eq_refl Logic.eq_refl).
 rewrite !NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 30 25 31 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39626:Store.acc 39626%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 30 25(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39626%num 39641%num 30 25(195,65)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39641%num 14936%num 30 0(188,86)Logic.eq_refl Logic.eq_refl).
 rewrite !NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 30 25 31 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma selected_39566_0:is_zero(Store.acc 32868%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 30 25(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 0 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 have Z32843:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39566 value_39623 value_39624 value_39625 value_39627 value_39629 value_39631 value_39633 Valid Active Z32743 Z32768 Z32793 Z32818 Z32843 extract_39635 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39566_1:is_zero(Store.acc 32843%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 30 25(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 1 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39566 value_39623 value_39624 value_39625 value_39627 value_39629 value_39631 Valid Active Z32743 Z32768 Z32793 Z32818 extract_39634 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39566_2:is_zero(Store.acc 32818%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 30 25(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 2 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 2 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 2 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 2 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39566 value_39623 value_39624 value_39625 value_39627 value_39629 Valid Active Z32743 Z32768 Z32793 extract_39632 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39566_3:is_zero(Store.acc 32768%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 30 25(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 3 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 3 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39566 value_39623 value_39624 value_39625 Valid Active Z32743 extract_39628 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39566_4:is_zero(Store.acc 32793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 30 25(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 4 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 4 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 4 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39566 value_39623 value_39624 value_39625 value_39627 Valid Active Z32743 Z32768 extract_39630 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39566_5:is_zero(Store.acc 32743%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 30 25(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 5 Logic.eq_refl Active.
 rewrite value_39566 value_39623 value_39624 Valid Active  extract_39626 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Theorem selected_39566 n:n<6 ->is_zero(Store.acc(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.guard n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 30 25(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound.
 - exact selected_39566_0.
 - exact selected_39566_1.
 - exact selected_39566_2.
 - exact selected_39566_3.
 - exact selected_39566_4.
 - exact selected_39566_5.
Qed.
Lemma value_39545:Store.acc 39545%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 39642%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,63)39545%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39642:TE.vtyp 39642%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39642 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma value_39642:Store.acc 39642%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 1 else Store.acc 39643%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,62)39642%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39643:TE.vtyp 39643%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39643 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39643:Store.acc 39643%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32743%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39644%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39645%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,61)39643%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39644:TE.vtyp 39644%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39644 in Value.
 have T39645:TE.vtyp 39645%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39645 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32743%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39644:Store.acc 39644%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32768%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39646%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39647%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,60)39644%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39646:TE.vtyp 39646%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39646 in Value.
 have T39647:TE.vtyp 39647%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39647 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32768%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39646:Store.acc 39646%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39648%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39649%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,59)39646%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39648:TE.vtyp 39648%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39648 in Value.
 have T39649:TE.vtyp 39649%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39649 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39648:Store.acc 39648%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32818%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39650%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39651%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,58)39648%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39650:TE.vtyp 39650%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39650 in Value.
 have T39651:TE.vtyp 39651%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39651 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32818%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39650:Store.acc 39650%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32843%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39652%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39653%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,57)39650%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39652:TE.vtyp 39652%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39652 in Value.
 have T39653:TE.vtyp 39653%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39653 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32843%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39652:Store.acc 39652%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32868%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39654%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39655%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,56)39652%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39654:TE.vtyp 39654%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39654 in Value.
 have T39655:TE.vtyp 39655%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39655 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32868%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma extract_39655:Store.acc 39655%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 7 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39655%num 32889%num 7 7(195,49)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32889%num 39616%num 7 0(195,48)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39616%num 32890%num 11 0(195,47)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32890%num 39658%num 14 0(195,46)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39658%num 36458%num 19 0(188,118)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36458%num 39636%num 24 0(188,117)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39636%num 14936%num 30 0(188,116)Logic.eq_refl Logic.eq_refl).
 rewrite !NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 8 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 12 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 15 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 20 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 25 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 31 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39653:Store.acc 39653%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 7 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39653%num 32864%num 7 7(195,45)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32864%num 39617%num 7 0(195,44)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39617%num 32865%num 11 0(195,43)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32865%num 39659%num 14 0(195,42)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39659%num 36459%num 19 0(188,112)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36459%num 39637%num 24 0(188,111)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39637%num 14936%num 30 0(188,110)Logic.eq_refl Logic.eq_refl).
 rewrite !NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 8 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 12 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 15 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 20 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 25 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 31 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39651:Store.acc 39651%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 7 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39651%num 32839%num 7 7(195,41)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32839%num 39618%num 7 0(195,40)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39618%num 32840%num 11 0(195,39)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32840%num 39660%num 14 0(195,38)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39660%num 36460%num 19 0(188,106)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36460%num 39638%num 24 0(188,105)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39638%num 14936%num 30 0(188,104)Logic.eq_refl Logic.eq_refl).
 rewrite !NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 8 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 12 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 15 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 20 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 25 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 31 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39647:Store.acc 39647%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 7 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39647%num 32789%num 7 7(195,33)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32789%num 39620%num 7 0(195,32)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39620%num 32790%num 11 0(195,31)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32790%num 39662%num 14 0(195,30)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39662%num 36462%num 19 0(188,94)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36462%num 39640%num 24 0(188,93)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39640%num 14936%num 30 0(188,92)Logic.eq_refl Logic.eq_refl).
 rewrite !NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 8 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 12 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 15 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 20 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 25 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 31 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39649:Store.acc 39649%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 7 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39649%num 32814%num 7 7(195,37)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32814%num 39619%num 7 0(195,36)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39619%num 32815%num 11 0(195,35)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32815%num 39661%num 14 0(195,34)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39661%num 36461%num 19 0(188,100)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36461%num 39639%num 24 0(188,99)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39639%num 14936%num 30 0(188,98)Logic.eq_refl Logic.eq_refl).
 rewrite !NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 8 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 12 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 15 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 20 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 25 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 31 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39645:Store.acc 39645%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 7 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39645%num 32764%num 7 7(195,29)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32764%num 39621%num 7 0(195,28)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39621%num 32765%num 11 0(195,27)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32765%num 39663%num 14 0(195,26)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39663%num 36463%num 19 0(188,88)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36463%num 39641%num 24 0(188,87)Logic.eq_refl Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39641%num 14936%num 30 0(188,86)Logic.eq_refl Logic.eq_refl).
 rewrite !NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 8 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 12 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 15 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 20 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 25 _ Logic.eq_refl).
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 7 7 31 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma selected_39545_0:is_zero(Store.acc 32868%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39545%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 7 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 0 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 have Z32843:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39545 value_39642 value_39643 value_39644 value_39646 value_39648 value_39650 value_39652 Valid Active Z32743 Z32768 Z32793 Z32818 Z32843 extract_39655 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39545_1:is_zero(Store.acc 32843%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39545%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 7 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 1 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39545 value_39642 value_39643 value_39644 value_39646 value_39648 value_39650 Valid Active Z32743 Z32768 Z32793 Z32818 extract_39653 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39545_2:is_zero(Store.acc 32818%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39545%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 7 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 2 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 2 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 2 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 2 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39545 value_39642 value_39643 value_39644 value_39646 value_39648 Valid Active Z32743 Z32768 Z32793 extract_39651 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39545_3:is_zero(Store.acc 32768%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39545%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 7 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 3 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 3 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39545 value_39642 value_39643 value_39644 Valid Active Z32743 extract_39647 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39545_4:is_zero(Store.acc 32793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39545%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 7 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 4 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 4 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 4 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39545 value_39642 value_39643 value_39644 value_39646 Valid Active Z32743 Z32768 extract_39649 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39545_5:is_zero(Store.acc 32743%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39545%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 7 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 5 Logic.eq_refl Active.
 rewrite value_39545 value_39642 value_39643 Valid Active  extract_39645 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Theorem selected_39545 n:n<6 ->is_zero(Store.acc(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.guard n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39545%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 7 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound.
 - exact selected_39545_0.
 - exact selected_39545_1.
 - exact selected_39545_2.
 - exact selected_39545_3.
 - exact selected_39545_4.
 - exact selected_39545_5.
Qed.
Lemma value_39568:Store.acc 39568%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 39664%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,25)39568%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39664:TE.vtyp 39664%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39664 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma value_39664:Store.acc 39664%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 1 else Store.acc 39665%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,24)39664%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39665:TE.vtyp 39665%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39665 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39665:Store.acc 39665%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32743%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39666%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39667%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,23)39665%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39666:TE.vtyp 39666%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39666 in Value.
 have T39667:TE.vtyp 39667%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39667 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32743%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39666:Store.acc 39666%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32768%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39668%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39669%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,22)39666%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39668:TE.vtyp 39668%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39668 in Value.
 have T39669:TE.vtyp 39669%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39669 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32768%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39668:Store.acc 39668%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39670%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39671%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,21)39668%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39670:TE.vtyp 39670%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39670 in Value.
 have T39671:TE.vtyp 39671%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39671 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39670:Store.acc 39670%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32818%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39672%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39673%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,20)39670%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39672:TE.vtyp 39672%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39672 in Value.
 have T39673:TE.vtyp 39673%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39673 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32818%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39672:Store.acc 39672%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32843%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 39674%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 39675%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,19)39672%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39674:TE.vtyp 39674%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39674 in Value.
 have T39675:TE.vtyp 39675%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39675 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32843%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_39674:Store.acc 39674%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32868%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 1 else Store.acc 39676%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(195,18)39674%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T39676:TE.vtyp 39676%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T39676 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32868%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma extract_39676:Store.acc 39676%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 31 31(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39676%num 14936%num 31 31(195,17)Logic.eq_refl Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39675:Store.acc 39675%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 31 31(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39675%num 14936%num 31 31(195,16)Logic.eq_refl Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39673:Store.acc 39673%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 31 31(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39673%num 14936%num 31 31(195,15)Logic.eq_refl Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39669:Store.acc 39669%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 31 31(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39669%num 14936%num 31 31(195,13)Logic.eq_refl Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39671:Store.acc 39671%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 31 31(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39671%num 14936%num 31 31(195,14)Logic.eq_refl Logic.eq_refl).
 reflexivity.
Qed.
Lemma extract_39667:Store.acc 39667%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 31 31(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39667%num 14936%num 31 31(195,12)Logic.eq_refl Logic.eq_refl).
 reflexivity.
Qed.
Lemma selected_39568_0:is_zero(Store.acc 32868%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39568%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 31 31(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 0 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 have Z32843:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39568 value_39664 value_39665 value_39666 value_39668 value_39670 value_39672 value_39674 Valid Active Z32743 Z32768 Z32793 Z32818 Z32843 extract_39676 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39568_1:is_zero(Store.acc 32843%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39568%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 31 31(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 1 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39568 value_39664 value_39665 value_39666 value_39668 value_39670 value_39672 Valid Active Z32743 Z32768 Z32793 Z32818 extract_39675 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39568_2:is_zero(Store.acc 32818%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39568%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 31 31(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 2 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 2 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 2 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 2 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39568 value_39664 value_39665 value_39666 value_39668 value_39670 Valid Active Z32743 Z32768 Z32793 extract_39673 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39568_3:is_zero(Store.acc 32768%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39568%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 31 31(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 3 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 3 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39568 value_39664 value_39665 value_39666 Valid Active Z32743 extract_39669 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39568_4:is_zero(Store.acc 32793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39568%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 31 31(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 4 Logic.eq_refl Active.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 4 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 4 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 rewrite value_39568 value_39664 value_39665 value_39666 value_39668 Valid Active Z32743 Z32768 extract_39671 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Lemma selected_39568_5:is_zero(Store.acc 32743%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39568%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 31 31(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view 5 Logic.eq_refl Active.
 rewrite value_39568 value_39664 value_39665 Valid Active  extract_39667 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract.
Qed.
Theorem selected_39568 n:n<6 ->is_zero(Store.acc(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.guard n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 39568%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 31 31(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound.
 - exact selected_39568_0.
 - exact selected_39568_1.
 - exact selected_39568_2.
 - exact selected_39568_3.
 - exact selected_39568_4.
 - exact selected_39568_5.
Qed.
End Actual.
Print Assumptions selected_39565.
End ReferenceBranchPayloadSlices.
