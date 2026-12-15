From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTBitwiseImmediateI JALRInstructionClasses JALRCaptureFunctionFields JALRPatternBits DUTDecodedInstructionSources DUTRawDecodedImmediate.
From NutProof Require DUTBranchOperandDecode DUTMemoryZeroWriteOperandDecode DUTBitwiseImmediateI DecoderMaskProjection.
Module DUTBranchSelectedOperands.








Lemma pattern_fit n word:NutProof.BranchInstruction.BranchInstruction.branch_pattern n(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word)<->NutProof.BranchInstruction.BranchInstruction.branch_pattern n word.
Proof. unfold NutProof.BranchInstruction.BranchInstruction.branch_pattern. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:32<=64)). reflexivity. Qed.
Lemma pattern_low2 n word:n<6 ->NutProof.BranchInstruction.BranchInstruction.branch_pattern n word ->low 2 word=ones 2.
Proof.
 move=>Bound Pattern.
 have Low:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 2(low 32 word)NutProof.BranchInstruction.BranchInstruction.branch_mask(NutProof.BranchInstruction.BranchInstruction.branch_literal n)Logic.eq_refl Pattern.
 rewrite(low_low _ (erefl true:2<=32))in Low.
 have Literal:low 2(NutProof.BranchInstruction.BranchInstruction.branch_literal n)=ones 2.
 { destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity. }
 by rewrite Literal in Low.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem alu_input_no_fault:
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0 ->
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> FU.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in FU.
 have[_[_ Actual]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view. rewrite Actual in FU.
 have[_ Same]:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.fault_copies view.
 unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 in FU.
 rewrite Same in FU. case Fault:(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in FU;first exact Fault. discriminate FU.
Qed.
Theorem actual_class n:n<6 ->
 NutProof.BranchInstruction.BranchInstruction.branch_pattern n(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0 ->
 NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)= 1.
Proof.
 move=>Bound Pattern Unit.
 have Clear:=alu_input_no_fault Unit.
 have Decoded:=DUTBranchOperandDecode.DUTBranchOperandDecode.branch_decoded_class view n Bound Pattern.
 have Equation:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_decoded_class view false.
 change(Store.acc 50658%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Equation.
 rewrite Decoded in Equation.
 have Size:=NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.decoded_class_bound(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have Tags:=f_equal to_nat Equation.
 rewrite(@to_nat_from_nat_bounded 4 _ Size)in Tags.
 have Decode:DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by symmetry;exact Tags.
 change((if is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))else 0)= 1).
 by rewrite Clear Decode.
Qed.
Theorem actual_sources n:n<6 ->
 NutProof.BranchInstruction.BranchInstruction.branch_pattern n(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0 ->
 Store.acc 3349%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 3348%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(extract 19 15(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) /\
 NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(extract 24 20(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Bound Pattern Unit.
 have Class:=actual_class n Bound Pattern Unit.
 have RawPattern:NutProof.BranchInstruction.BranchInstruction.branch_pattern n(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view). exact(proj2(pattern_fit n _)Pattern). }
 have Plain:NutProof.DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=false.
 { rewrite /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.is_compressed /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2(pattern_low2 n _ Bound RawPattern). reflexivity. }
 have PC:SourceKindTableSemantics.SourceKindTableSemantics.pc_source(NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have Imm:SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have[Left Right]:=NutProof.DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view false.
 have LeftKind:NutProof.DUTRawSourceKinds.DUTRawSourceKinds.kind1 false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=false.
 { rewrite /NutProof.DUTRawSourceKinds.DUTRawSourceKinds.kind1 PC andbF. reflexivity. }
 have RightKind:NutProof.DUTRawSourceKinds.DUTRawSourceKinds.kind2 false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=false by exact Imm.
 rewrite LeftKind in Left. rewrite RightKind in Right.
 split;first exact Left. split;first exact Right.
 unfold NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1,NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2. rewrite PC Imm Plain. split;reflexivity.
Qed.
End Actual.
Print Assumptions actual_sources.
End DUTBranchSelectedOperands.
