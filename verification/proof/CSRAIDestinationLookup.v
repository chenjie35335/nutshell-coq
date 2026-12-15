From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers.
From NutProof Require DUTRVCDestinationTag DUTDecoderFieldViews DUTRVCRegisterLookup DUTRVCPrimeFields ValueFlowTypedTargets.
From NutProof Require DUTRVCDestinationLookup CSRAIDestinationTag CSRAIRawSourceFields.
Module CSRAIDestinationLookup.
Import DUTRVCDestinationLookup.DUTRVCDestinationLookup.
Theorem actual_lookup {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50263%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7.
Proof.
 intros Pattern.
 have TagType:=proj1(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_priority view).
 have Tag:=CSRAIDestinationTag.CSRAIDestinationTag.selected_tag view Pattern.
 have[T0 W0]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 0(erefl true)(erefl true).
 have[T1 W1]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 1(erefl true)(erefl true).
 have[T2 W2]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 2(erefl true)(erefl true).
 have[T3 W3]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 3(erefl true)(erefl true).
 have[T4 W4]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 4(erefl true)(erefl true).
 have[T5 W5]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 5(erefl true)(erefl true).
 have[T6 W6]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 6(erefl true)(erefl true).
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 0) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 1) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 2) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 3) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 4) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 5) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 6)).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier.
 apply List.Forall_cons;[exact(conj TagType Tag)|].
 apply List.Forall_cons;[split;[exact T0|reflexivity]|].
 apply List.Forall_cons;[split;[exact T1|reflexivity]|].
 apply List.Forall_cons;[split;[exact T2|reflexivity]|].
 apply List.Forall_cons;[split;[exact T3|reflexivity]|].
 apply List.Forall_cons;[split;[exact T4|reflexivity]|].
 apply List.Forall_cons;[split;[exact T5|reflexivity]|].
 apply List.Forall_cons;[split;[exact T6|reflexivity]|].
 constructor. }
 have Equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
 { apply List.Forall_forall. intros st InNodes. have Actual:=member st InNodes.
   have Node:match st with Snode _ _=>true|_=>false end=true.
   { exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (erefl true:all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true)InNodes). }
   destruct st;try discriminate Node. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (type_source_snode_pending _ _ _ Actual)). }
 have Value:=proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Frontier Equations(certificate (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 0) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 1) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 2) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 3) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 4) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 5) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 6) W0 W1 W2 W3 W4 W5 W6)).
 rewrite Value. unfold DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at.
 change(Store.acc 50293%num(ActualRegisterLane.ActualRegisterLane.lane_store view)++[::false]=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7).
 rewrite(DUTRVCPrimeFields.DUTRVCPrimeFields.field_50293 view). reflexivity.
Qed.
End CSRAIDestinationLookup.
