From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers.
From NutProof Require Import ReferenceRFStandardSources.
From NutProof Require ReferenceMemoryForwardValidMask MemoryZeroStoreInstruction ReferenceMemoryInstructionRowsBindings.
Module ReferenceMemoryLeftRegisterSource.
Import ReferenceRFStandardSources.ReferenceRFStandardSources.
Theorem normal_tree_field {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 (exists r,List.In r(rows false) /\is_zero(Store.acc(control r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false) ->
 Store.acc(root false)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Low Selected.
 have Ready:List.Forall(ready(ActualRegisterLane.ActualRegisterLane.lane_store view))(rows false).
 { apply List.Forall_forall. intros r RM. exact(row_value view false r RM). }
 have Tree:=tree_evaluate _ _ Ready (connected_rows false).
 rewrite root_rows in Tree. cbn[tail_value] in Tree. rewrite Tree. apply evaluate_selected.
 - rewrite size_extract. destruct false;reflexivity.
 - apply List.Forall_forall. intros r RM. exact(active_leaf view false r RM Low).
 - exact Selected.
Qed.
Theorem normal_actual_field {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 (exists r,List.In r(rows false) /\is_zero(Store.acc(control r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false) ->
 Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Low Valid Selected.
 have Tree:=normal_tree_field view Low Selected.
 have RootType:=source_type view false (root false)(or_introl Logic.eq_refl).
 have EnableType:=source_type view false (enabled false)(or_intror(or_introl Logic.eq_refl)).
 have GateEq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (type_source_snode_pending _ _ _ (gate_member false)).
 have [_ Gate]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ GateEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr] in Gate. rewrite RootType in Gate.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Gate.
 cbn[LoFirrtl.type_of_fexpr] in Gate. rewrite RootType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Valid in Gate.
 change(Store.acc(enabled false)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(zext 0(Store.acc(root false)(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Gate.
 rewrite zext0 Tree in Gate.
 have Fit:forall word,LoCircuit.LoCircuit.fit(Fuint 5)(extract(hi false)(lo false)word)=extract(hi false)(lo false)word.
 { intro word.
   exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 19 15 word). }
 rewrite Fit in Gate.
 have OutputEq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (type_source_snode_pending _ _ _ (output_member false)).
 have [_ Output]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ OutputEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr] in Output. rewrite EnableType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Gate Fit in Output.
 exact Output.
Qed.
Print Assumptions normal_actual_field.
End ReferenceMemoryLeftRegisterSource.
