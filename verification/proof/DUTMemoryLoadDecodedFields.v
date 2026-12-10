From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTBitwiseImmediateI DUTMemoryLoadClass DUTMemoryZeroWriteOperandDecode DUTRawDecodedImmediate DUTImmediatePayloadFormats MemoryOrdinaryLoadInstruction.
Module DUTMemoryLoadDecodedFields.
Theorem actual_load_fields {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)size:
 size<7 ->MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern size(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 ->
 DUTRawSourceKinds.DUTRawSourceKinds.kind1 false(ActualRegisterLane.ActualRegisterLane.lane_store view)=false /\
 DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 false(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 3333%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Bound Pattern FU.
 have Clear:=DUTMemoryZeroWriteOperandDecode.DUTMemoryZeroWriteOperandDecode.lsu_input_no_fault view FU.
 have Decoded:=DUTMemoryLoadClass.DUTMemoryLoadClass.load_decoded_class view size Bound Pattern.
 have Equation:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_decoded_class view false.
 change(Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Equation.
 rewrite Decoded in Equation.
 have ClassBound:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.decoded_class_bound(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have Tags:=f_equal to_nat Equation. rewrite(@to_nat_from_nat_bounded 4 _ ClassBound)in Tags.
 have Decode:DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 4 by symmetry;exact Tags.
 have Tag:DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class false(ActualRegisterLane.ActualRegisterLane.lane_store view)= 4.
 { unfold DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class,DUTClassBitPatternTags.DUTClassBitPatternTags.fault_id,DUTRawRegisterSource.DUTRawRegisterSource.instruction. by rewrite Clear Decode. }
 have Low:low 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true].
 { rewrite -(low_low _ (erefl true:2<= 32))(DUTBitwiseImmediateI.DUTBitwiseImmediateI.source_word_low view)(low_low _ (erefl true:2<= 32)). exact(MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.normal_low_two size _ Bound Pattern). }
 have Plain:DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(ActualRegisterLane.ActualRegisterLane.lane_store view)=false.
 { unfold DUTRawRegisterSource.DUTRawRegisterSource.is_compressed. rewrite -(@low_as_extract 2 _ (erefl true:0<2))Low eqxx. reflexivity. }
 split.
 - unfold DUTRawSourceKinds.DUTRawSourceKinds.kind1,DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag. rewrite Tag. by rewrite andbF.
 - split.
   + unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1,DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag. rewrite Tag Plain. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _(size_extract 19 15 _)).
   + rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false)(DUTBitwiseImmediateI.DUTBitwiseImmediateI.normal_i_lookup false _ Tag Plain). reflexivity.
Qed.
Print Assumptions actual_load_fields.
End DUTMemoryLoadDecodedFields.
