From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CompressedMemoryDecodeSelection CompressedMemoryCaptureDecode CompressedMemoryImmediateFields DUTClassBitPatternTags DUTDecodedInstructionSources DUTRawRegisterSource DUTRawSourceKinds SourceKindTableSemantics DUTRVCDecodedRegisters DUTDestinationControlBindings DUTBitwiseDestinationPorts ImmediatePayloadNodeSemantics ParameterizedRFTransitionCone.
Module CompressedMemoryRawSourceFields.
Theorem actual_class {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.instruction_class op).
Proof. move=>Pattern. exact(proj2(proj2(CompressedMemoryCaptureDecode.CompressedMemoryCaptureDecode.base_fields view op Pattern))). Qed.
Theorem decoded_class {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.instruction_class op.
Proof.
 move=>Pattern. have Decoded:=actual_class view op Pattern.
 have Equation:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_decoded_class view false.
 change(Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Equation.
 rewrite Decoded in Equation. have Equal:=f_equal to_nat Equation.
 have Bound:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.decoded_class_bound(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 rewrite(@to_nat_from_nat_bounded 4 (CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.instruction_class op)(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.class_bound op))(@to_nat_from_nat_bounded 4 _ Bound)in Equal. exact(Logic.eq_sym Equal).
Qed.
Theorem normal_class {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view)=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.instruction_class op.
Proof. move=>Pattern Clear. rewrite /DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag /DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class /DUTClassBitPatternTags.DUTClassBitPatternTags.fault_id Clear(decoded_class view op Pattern). reflexivity. Qed.
Theorem normal_source_kinds {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3349%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 3348%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op].
Proof.
 move=>Pattern Clear. have Class:=normal_class view op Pattern Clear.
 have[Left Right]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view false.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind1 in Left. unfold DUTRawSourceKinds.DUTRawSourceKinds.kind2 in Right.
 rewrite Class /SourceKindTableSemantics.SourceKindTableSemantics.pc_source /SourceKindTableSemantics.SourceKindTableSemantics.immediate_source in Left,Right.
 destruct op;cbn[CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.instruction_class CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store]in Left,Right|-*;rewrite andbF in Left;exact(conj Left Right).
Qed.
Theorem normal_indices {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3345%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.source_tag op)(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))) /\
 Store.acc 3344%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=(if CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op then LoCircuit.LoCircuit.fit(Fuint 5)(DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.second_tag op)(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)))else zeros 5).
Proof.
 move=>Pattern Clear. have Class:=normal_class view op Pattern Clear.
 have PC:SourceKindTableSemantics.SourceKindTableSemantics.pc_source(DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class;destruct op;reflexivity.
 have Imm:SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))= ~~CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op by rewrite Class;destruct op;reflexivity.
 have Compressed:=CompressedMemoryImmediateFields.CompressedMemoryImmediateFields.compressed view op Pattern. have[Tag1 Tag2]:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.actual_read_tags view op Pattern.
 have[Read1 Read2]:=DUTRawRegisterSource.DUTRawRegisterSource.actual_read_contract view false. have[Select1 Select2]:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.actual_selection view false.
 rewrite Select1 in Read1. rewrite Select2 in Read2. unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 in Read1. unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 in Read2.
 rewrite PC Compressed Tag1 in Read1. rewrite Imm Compressed Tag2 in Read2.
 split.
 - exact Read1.
 - rewrite Read2. case Store:(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op).
   + reflexivity.
   + exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (size_zeros 5)).
Qed.
Theorem actual_write_port {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 3343%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) && ~~CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op].
Proof.
 move=>Pattern. have Class:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view false.
 unfold DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class in Class. rewrite(decoded_class view op Pattern)in Class.
 change(Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(if is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.instruction_class op else 0))in Class.
 have All:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
 have Node:=proj1(List.Forall_forall _ _)All _ (or_introl Logic.eq_refl).
 have[_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)49905%num 49965%num 2 2 Node.
 rewrite(proj1(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))Value Class.
 destruct op;case:(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Print Assumptions normal_indices.
Print Assumptions actual_write_port.
End CompressedMemoryRawSourceFields.
