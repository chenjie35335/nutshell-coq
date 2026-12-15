From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers.
From NutProof Require DUTRVCDestinationTag DUTDecoderFieldViews DUTRVCRegisterLookup DUTRVCPrimeFields ValueFlowTypedTargets.
From NutProof Require CRegisterAddDestinationLookup DUTRVCDestinationLookup CompressedMemoryDestinationTag DUTRVCInstructionFields ReferenceRFStandardSourceLeaves.
Module CompressedMemoryDestinationLookup.
Import DUTRVCDestinationLookup.DUTRVCDestinationLookup.

Definition frontier op rs rt rd crs1 crs2 prime1 prime2 :=
 [::(50303%num,(Fuint 4,from_nat 4(CompressedMemoryDestinationTag.CompressedMemoryDestinationTag.tag op)));(50268%num,(Fuint 5,rs));(50265%num,(Fuint 5,rt));(50262%num,(Fuint 5,rd));(50297%num,(Fuint 5,crs1));(50295%num,(Fuint 5,crs2));(50293%num,(Fuint 4,prime1));(50291%num,(Fuint 4,prime2))].
Definition selected op rd prime2:=match op with CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLW|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLD=>prime2++[::false]|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLWSP|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLDSP=>rd|_=>zeros 5 end.
Lemma certificate op rs rt rd crs1 crs2 prime1 prime2 : size rs=5 ->size rt=5 ->size rd=5 ->size crs1=5 ->size crs2=5 ->size prime1=4 ->size prime2=4 ->
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 50263%num(Fuint 5)(selected op rd prime2)(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier op rs rt rd crs1 crs2 prime1 prime2)nodes)=true.
Proof.
 intros RS RT RD C1 C2 P1 P2.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape rs 5 RS.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape rt 5 RT.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape rd 5 RD.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape crs1 5 C1.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape crs2 5 C2.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape prime1 4 P1.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape prime2 4 P2.
 destruct op;vm_compute;repeat match goal with b:_|-_=>let T:=type of b in unify T bool;match goal with|-context[b]=>destruct b end end;reflexivity.
Qed.
Definition destination op word:=match op with CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLW|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLD=>cat(extract 4 2 word)(from_nat 2 1)|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLWSP|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLDSP=>extract 11 7 word|_=>zeros 5 end.
Lemma destination_size op word:size(destination op word)=5.
Proof. destruct op;try exact(size_extract 11 7 word);try exact(size_zeros 5);change(size(cat(extract 4 2 word)(from_nat 2 1))=5);rewrite size_cat size_extract;reflexivity. Qed.
Lemma prime_format word:from_nat 4(8+to_nat(extract 4 2 word))++[::false]=cat(extract 4 2 word)(from_nat 2 1).
Proof.
 move:(size_extract 4 2 word). generalize(extract 4 2 word)=>w Width.
 do 3(destruct w as[|? w];first discriminate Width). destruct w;last discriminate Width.
 vm_compute;repeat match goal with b:bool|-_=>match goal with|-context[b]=>destruct b end end;reflexivity.
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_lookup {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50263%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=destination op(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Pattern.
 have TagType:=proj1(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_priority view).
 have Tag:=CompressedMemoryDestinationTag.CompressedMemoryDestinationTag.selected_tag view op Pattern.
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
 rewrite Value. unfold DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at.
 destruct op;try reflexivity.
 -  change(Store.acc 50291%num(ActualRegisterLane.ActualRegisterLane.lane_store view)++[::false]=cat(extract 4 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)))(from_nat 2 1)).
 rewrite(DUTRVCPrimeFields.DUTRVCPrimeFields.field_50291 view)(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _). exact(prime_format _).
 -  change(Store.acc 50291%num(ActualRegisterLane.ActualRegisterLane.lane_store view)++[::false]=cat(extract 4 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)))(from_nat 2 1)).
 rewrite(DUTRVCPrimeFields.DUTRVCPrimeFields.field_50291 view)(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _). exact(prime_format _).
 -  change(Store.acc 50262%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 rewrite(DUTRVCInstructionFields.DUTRVCInstructionFields.field_50262 view). exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
 -  change(Store.acc 50262%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 rewrite(DUTRVCInstructionFields.DUTRVCInstructionFields.field_50262 view). exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).

Qed.
End CompressedMemoryDestinationLookup.
