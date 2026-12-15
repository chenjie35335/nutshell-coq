From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers.
From NutProof Require DUTRVCDestinationTag DUTDecoderFieldViews DUTRVCRegisterLookup DUTRVCPrimeFields ValueFlowTypedTargets.
From NutProof Require DUTRVCDestinationLookup CControlDestinationTag CControlCaptureDecode.
Module CControlDestinationLookup.
Import DUTRVCDestinationLookup.DUTRVCDestinationLookup.
Definition destination op:=match op with CControlCaptureDecode.CControlCaptureDecode.O.CJALR=>from_nat 5 1|_=>zeros 5 end.
Definition frontier op rs rt rd crs1 crs2 prime1 prime2 :=
 [::(50303%num,(Fuint 4,from_nat 4(CControlDestinationTag.CControlDestinationTag.tag op)));(50268%num,(Fuint 5,rs));(50265%num,(Fuint 5,rt));(50262%num,(Fuint 5,rd));(50297%num,(Fuint 5,crs1));(50295%num,(Fuint 5,crs2));(50293%num,(Fuint 4,prime1));(50291%num,(Fuint 4,prime2))].
Lemma certificate op rs rt rd crs1 crs2 prime1 prime2 : size rs=5 ->size rt=5 ->size rd=5 ->size crs1=5 ->size crs2=5 ->size prime1=4 ->size prime2=4 ->
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 50263%num(Fuint 5)(destination op)(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier op rs rt rd crs1 crs2 prime1 prime2)nodes)=true.
Proof.
 intros RS RT RD C1 C2 P1 P2.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape rs 5 RS.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape rt 5 RT.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape rd 5 RD.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape crs1 5 C1.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape crs2 5 C2.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape prime1 4 P1.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape prime2 4 P2.
 destruct op;vm_compute;repeat match goal with b:bool|-_=>match goal with|-context[b]=>destruct b end end;reflexivity.
Qed.

Theorem actual_lookup {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op :
 CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50263%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=destination op.
Proof.
 intros Pattern.
 have TagType:=proj1(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_priority view).
 have Tag:=CControlDestinationTag.CControlDestinationTag.selected_tag view op Pattern.
 have[T0 W0]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 0(erefl true)(erefl true).
 have[T1 W1]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 1(erefl true)(erefl true).
 have[T2 W2]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 2(erefl true)(erefl true).
 have[T3 W3]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 3(erefl true)(erefl true).
 have[T4 W4]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 4(erefl true)(erefl true).
 have[T5 W5]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 5(erefl true)(erefl true).
 have[T6 W6]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 6(erefl true)(erefl true).
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier op (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 0) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 1) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 2) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 3) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 4) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 5) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 6)).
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
 have Value:=proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Frontier Equations(certificate op (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 0) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 1) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 2) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 3) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 4) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 5) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 6) W0 W1 W2 W3 W4 W5 W6)).
 rewrite Value. reflexivity.
Qed.
End CControlDestinationLookup.
