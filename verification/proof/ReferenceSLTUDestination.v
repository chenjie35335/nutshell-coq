From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceBitwiseDestination ReferenceSLTUGuardExclusion ReferenceSLTUSourceIndices.
Module ReferenceSLTUDestination.
Import ReferenceRFStandardSources.ReferenceRFStandardSources.
Import ReferenceBitwiseDestination.ReferenceBitwiseDestination.
Lemma selected_rows :all(fun r=>(control r==33676%num)==>(leaf r==34819%num))rows=true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_member:33676%num \in map control rows=true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_leaf {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34819%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34819%num 33750%num 11 7(237,7)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33750%num 33751%num 11 0(237,6)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33751%num 34855%num 14 0(237,5)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34855%num 36450%num 19 0(189,34)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36450%num 14936%num 24 0(189,33)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Theorem tree_field {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc(33676%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(34688%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc(14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Active.
 have Ready:List.Forall(ready(ActualRegisterLane.ActualRegisterLane.lane_store view))rows.
 { apply List.Forall_forall. intros r RM. exact(row_value view r RM). }
 have Tree:=tree_evaluate _ _ Ready connected_rows.
 change(Store.acc(34688%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=evaluate(ActualRegisterLane.ActualRegisterLane.lane_store view)rows)in Tree.
 rewrite Tree. apply evaluate_selected;first by rewrite size_extract.
 - apply List.Forall_forall. intros r RM Selected.
   case Same:(control r==33676%num).
   + have Leaf:=TFN.all_list_member _ _ _ _ selected_rows RM.
     rewrite Same in Leaf. move/eqP:Leaf=>Leaf. rewrite Leaf. exact(selected_leaf view).
   + have Member:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (TFN.all_list_member _ _ _ _ guards_member RM).
     have Zero:=ReferenceSLTUGuardExclusion.ReferenceSLTUGuardExclusion.family_excludes view Active _ Member ltac:(by rewrite Same).
     rewrite Zero in Selected. discriminate Selected.
 - have Member:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ selected_member.
   apply List.in_map_iff in Member as[r[Same RM]]. exists r. split;first exact RM. by rewrite Same.
Qed.
Theorem actual_field {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc(33676%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(15936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7 (Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Active.
 have [Valid [_ Instruction]]:=ReferenceSLTUSourceIndices.ReferenceSLTUSourceIndices.active_instruction view Active.
 have Tree:=tree_field view Active.
 have RootType:=source_type view (34688%num)(or_introl Logic.eq_refl).
 have EnableType:=source_type view (34687%num)(or_intror(or_introl Logic.eq_refl)).
 have GateEq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (type_source_snode_pending _ _ _ (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (237,127) Logic.eq_refl)).
 have [_ Gate]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ GateEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr] in Gate. rewrite RootType in Gate.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Gate.
 cbn[LoFirrtl.type_of_fexpr] in Gate. rewrite RootType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Valid in Gate.
 change(Store.acc(34687%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(zext 0(Store.acc(34688%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Gate.
 rewrite zext0 Tree in Gate.
 have Fit:forall word,LoCircuit.LoCircuit.fit(Fuint 5)(extract 11 7 word)=extract 11 7 word.
 { intro word. exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 word). }
 rewrite Fit in Gate.
 have OutputEq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (type_source_snode_pending _ _ _ (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (238,0) Logic.eq_refl)).
 have [_ Output]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ OutputEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr] in Output. rewrite EnableType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Gate Fit Instruction in Output.
 rewrite Output. apply ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low. reflexivity.
Qed.
Print Assumptions tree_field.
Print Assumptions actual_field.
End ReferenceSLTUDestination.
