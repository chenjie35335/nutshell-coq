From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceCPCFlagTypes ReferenceCControlExclusion ReferenceCJumpExplicitPC ReferenceImmediateMuxSemantics ReferenceMULGuardExclusion IMNoExceptionPCControl.
Module ReferenceCJumpSetPC.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac field:=apply(ReferenceCPCFlagTypes.ReferenceCPCFlagTypes.actual_type view);cbn[ReferenceCPCFlagTypes.ReferenceCPCFlagTypes.targets List.In];tauto.
Lemma value_26819:Store.acc 26819%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(if is_zero(Store.acc 26832%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 26833%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else [::true]).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(307,72)26819%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have T26833:TE.vtyp 26833%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T26833 !zext0 in Value.
 case:(is_zero(Store.acc 26832%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_26806:Store.acc 26806%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(if is_zero(Store.acc 26816%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 26819%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else [::true]).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(307,86)26806%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have T26819:TE.vtyp 26819%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T26819 !zext0 in Value.
 case:(is_zero(Store.acc 26816%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_26793:Store.acc 26793%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(if is_zero(Store.acc 26805%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 26806%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else [::true]).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(307,96)26793%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have T26806:TE.vtyp 26806%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T26806 !zext0 in Value.
 case:(is_zero(Store.acc 26805%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_26737:Store.acc 26737%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(if is_zero(Store.acc 26790%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 26793%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else [::true]).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(307,107)26737%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have T26793:TE.vtyp 26793%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T26793 !zext0 in Value.
 case:(is_zero(Store.acc 26790%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_26683:Store.acc 26683%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(if is_zero(Store.acc 26736%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 26737%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 26738%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(308,30)26683%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have T26738:TE.vtyp 26738%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have T26737:TE.vtyp 26737%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T26738 T26737 !zext0 in Value.
 case:(is_zero(Store.acc 26736%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_21071:Store.acc 21071%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(if is_zero(Store.acc 26682%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 26683%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 26684%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(308,80)21071%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have T26684:TE.vtyp 26684%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have T26683:TE.vtyp 26683%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T26684 T26683 !zext0 in Value.
 case:(is_zero(Store.acc 26682%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_20871:Store.acc 20871%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(if is_zero(Store.acc 21070%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 21071%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 21072%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(354,21)20871%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have T21072:TE.vtyp 21072%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have T21071:TE.vtyp 21071%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T21072 T21071 !zext0 in Value.
 case:(is_zero(Store.acc 21070%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_15249:Store.acc 15249%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(if is_zero(Store.acc 20870%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 20871%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 20872%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(355,119)15249%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have T20872:TE.vtyp 20872%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have T20871:TE.vtyp 20871%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T20872 T20871 !zext0 in Value.
 case:(is_zero(Store.acc 20870%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_15248:Store.acc 15248%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(if is_zero(Store.acc 14810%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 15249%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 15250%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(399,84)15248%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have T15250:TE.vtyp 15250%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have T15249:TE.vtyp 15249%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T15250 T15249 !zext0 in Value.
 case:(is_zero(Store.acc 14810%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_15247:Store.acc 15247%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(if is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then [::false]else Store.acc 15248%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(399,85)15247%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have T15248:TE.vtyp 15248%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T15248 !zext0 in Value.
 case:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Theorem cj_setpc:
 is_zero(Store.acc 26832%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 15249%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Selected.
 have Zero:=ReferenceCControlExclusion.ReferenceCControlExclusion.excludes_control view ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870 ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.selected_rows List.In];tauto)ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.control_rows ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto)(erefl true)Selected.
 rewrite value_15249 Zero. clear Zero.
 have Zero:=ReferenceCControlExclusion.ReferenceCControlExclusion.excludes_control view ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070 ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.selected_rows List.In];tauto)ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.control_rows ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto)(erefl true)Selected.
 rewrite value_20871 Zero. clear Zero.
 have Zero:=ReferenceCControlExclusion.ReferenceCControlExclusion.excludes_control view ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682 ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.selected_rows List.In];tauto)ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.control_rows ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto)(erefl true)Selected.
 rewrite value_21071 Zero. clear Zero.
 have Zero:=ReferenceCControlExclusion.ReferenceCControlExclusion.excludes_control view ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736 ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.selected_rows List.In];tauto)ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.control_rows ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto)(erefl true)Selected.
 rewrite value_26683 Zero. clear Zero.
 have Zero:=ReferenceCControlExclusion.ReferenceCControlExclusion.excludes_control view ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790 ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.selected_rows List.In];tauto)ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.control_rows ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto)(erefl true)Selected.
 rewrite value_26737 Zero. clear Zero.
 have Zero:=ReferenceCControlExclusion.ReferenceCControlExclusion.excludes_control view ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805 ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.selected_rows List.In];tauto)ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.control_rows ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto)(erefl true)Selected.
 rewrite value_26793 Zero. clear Zero.
 have Zero:=ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.disabled_false view.
 rewrite value_26806 Zero. clear Zero.
 rewrite value_26819 Selected. reflexivity.
Qed.
Theorem cjr_setpc:
 is_zero(Store.acc 26805%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 15249%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Selected.
 have Zero:=ReferenceCControlExclusion.ReferenceCControlExclusion.excludes_control view ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870 ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.selected_rows List.In];tauto)ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.control_rows ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto)(erefl true)Selected.
 rewrite value_15249 Zero. clear Zero.
 have Zero:=ReferenceCControlExclusion.ReferenceCControlExclusion.excludes_control view ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070 ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.selected_rows List.In];tauto)ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.control_rows ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto)(erefl true)Selected.
 rewrite value_20871 Zero. clear Zero.
 have Zero:=ReferenceCControlExclusion.ReferenceCControlExclusion.excludes_control view ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682 ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.selected_rows List.In];tauto)ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.control_rows ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto)(erefl true)Selected.
 rewrite value_21071 Zero. clear Zero.
 have Zero:=ReferenceCControlExclusion.ReferenceCControlExclusion.excludes_control view ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736 ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.selected_rows List.In];tauto)ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.control_rows ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto)(erefl true)Selected.
 rewrite value_26683 Zero. clear Zero.
 have Zero:=ReferenceCControlExclusion.ReferenceCControlExclusion.excludes_control view ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790 ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.selected_rows List.In];tauto)ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.control_rows ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto)(erefl true)Selected.
 rewrite value_26737 Zero. clear Zero.
 rewrite value_26793 Selected. reflexivity.
Qed.
Theorem cjalr_setpc:
 is_zero(Store.acc 26790%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 15249%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Selected.
 have Zero:=ReferenceCControlExclusion.ReferenceCControlExclusion.excludes_control view ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870 ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.selected_rows List.In];tauto)ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.control_rows ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto)(erefl true)Selected.
 rewrite value_15249 Zero. clear Zero.
 have Zero:=ReferenceCControlExclusion.ReferenceCControlExclusion.excludes_control view ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070 ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.selected_rows List.In];tauto)ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.control_rows ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto)(erefl true)Selected.
 rewrite value_20871 Zero. clear Zero.
 have Zero:=ReferenceCControlExclusion.ReferenceCControlExclusion.excludes_control view ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682 ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.selected_rows List.In];tauto)ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.control_rows ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto)(erefl true)Selected.
 rewrite value_21071 Zero. clear Zero.
 have Zero:=ReferenceCControlExclusion.ReferenceCControlExclusion.excludes_control view ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736 ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.selected_rows List.In];tauto)ltac:(cbn[ReferenceCControlExclusion.ReferenceCControlExclusion.control_rows ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.control_rows List.In];tauto)(erefl true)Selected.
 rewrite value_26683 Zero. clear Zero.
 rewrite value_26737 Selected. reflexivity.
Qed.
Lemma explicit_flag:
 Store.acc 15249%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.reference_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 15241%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Raw Valid NoException Reset.
 have Clear:=IMNoExceptionPCControl.IMNoExceptionPCControl.reference_raise_clear view NoException Reset.
 have[T46 V46]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(399,86)15246%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T46,V46.
 have T47:TE.vtyp 15247%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T47 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref value_15247 Valid value_15248 Clear Raw in V46.
 change(Store.acc 15246%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V46.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(399,87)15241%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite T46 T47 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V46 in Value.
 exact Value.
Qed.
End Actual.
End ReferenceCJumpSetPC.
