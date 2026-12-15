From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import TypeFlowCertificates ReferenceAddPathTypeMembers.
From NutProof Require ReferencePlainZeroDestination ReferenceBitwiseDestination ReferenceRFStandardSourceGuards.
Module ReferenceRFStandardDestination.
Import ReferenceRFStandardSources.ReferenceRFStandardSources.
Import ReferenceBitwiseDestination.ReferenceBitwiseDestination.

Lemma active_leaf {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)r:
 List.In r rows ->low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 is_zero(Store.acc(control r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(leaf r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Member Low Active.
 have /orP[Standard|Compressed]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferencePlainZeroDestination.ReferencePlainZeroDestination.leaf_or_compressed Member.
 - have LM:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Standard.
   exact(proj1(List.Forall_forall _ _)(NutProof.ReferencePlainZeroDestination.ReferencePlainZeroDestination.leaves_actual view)_ LM).
 - have CM:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Compressed.
   apply List.in_map_iff in CM as[row[Same CM]].
   have Off:=ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.compressed_guard_false row view CM Low.
   rewrite Same in Off. rewrite Off in Active. discriminate Active.
Qed.
Theorem tree_field {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 (exists r,List.In r rows /\is_zero(Store.acc(control r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false) ->
 Store.acc 34688%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Low Selected.
 have Ready:List.Forall(ready(ActualRegisterLane.ActualRegisterLane.lane_store view))rows.
 { apply List.Forall_forall. move=>r Member. exact(row_value view r Member). }
 have Tree:=tree_evaluate _ _ Ready connected_rows.
 change(Store.acc 34688%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=evaluate(ActualRegisterLane.ActualRegisterLane.lane_store view)rows)in Tree.
 rewrite Tree. apply evaluate_selected;first by rewrite size_extract.
 - apply List.Forall_forall. move=>r Member. exact(active_leaf view r Member Low).
 - exact Selected.
Qed.
Theorem actual_field {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=low 32(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 (exists r,List.In r rows /\is_zero(Store.acc(control r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false) ->
 Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Low Valid Instruction Selected. have Tree:=tree_field view Low Selected.
 have RootType:=source_type view 34688%num(or_introl Logic.eq_refl).
 have EnableType:=source_type view 34687%num(or_intror(or_introl Logic.eq_refl)).
 have GateEq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (type_source_snode_pending _ _ _ (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(237,127)Logic.eq_refl)).
 have[_ Gate]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ GateEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Gate. rewrite RootType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Gate.
 cbn[LoFirrtl.type_of_fexpr]in Gate. rewrite RootType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Valid in Gate.
 change(Store.acc 34687%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(zext 0(Store.acc 34688%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Gate.
 rewrite zext0 Tree(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _)in Gate.
 have OutputEq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (type_source_snode_pending _ _ _ (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(238,0)Logic.eq_refl)).
 have[_ Output]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ OutputEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Output. rewrite EnableType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Gate(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _)Instruction in Output.
 rewrite Output. exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ Logic.eq_refl).
Qed.
Print Assumptions actual_field.
End ReferenceRFStandardDestination.
