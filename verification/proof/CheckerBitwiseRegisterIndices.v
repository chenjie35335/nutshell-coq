From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CheckerBitwiseOperandSources ReferenceDUTBitwiseFunction DUTBitwiseSourceKinds EXIssueOperandSelection DUTBitwiseImmediateI DUTDecodedInstructionSources.
Module CheckerBitwiseRegisterIndices.
Lemma normal_indices {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f:
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.pattern(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3345%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 (DUTBitwiseSourceKinds.DUTBitwiseSourceKinds.immediate f=false ->
 Store.acc 3344%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Ordinary Pattern Normal.
 have[Mask Literal]:=DUTBitwiseImmediateI.DUTBitwiseImmediateI.pattern_bits f Ordinary.
 have Bits:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 2 _ _ _ Mask Pattern.
 rewrite(low_low _ (erefl true:2<=32))Literal in Bits.
 have WordBits:low 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true].
 { rewrite -(low_low _ (erefl true:2<=32))(DUTBitwiseImmediateI.DUTBitwiseImmediateI.source_word_low view)(low_low _ (erefl true:2<=32)). exact Bits. }
 have Plain:DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(ActualRegisterLane.ActualRegisterLane.lane_store view)=false.
 { unfold DUTRawRegisterSource.DUTRawRegisterSource.is_compressed.
   have Extract:extract 1 0(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=low 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)) by symmetry;exact(@low_as_extract 2 _ (erefl true:0<2)).
   by rewrite Extract WordBits eqxx. }
 have [PC[Imm _]]:=DUTBitwiseSourceKinds.DUTBitwiseSourceKinds.normal_source_kinds view f Ordinary Pattern Normal.
 have [Read1 Read2]:=DUTRawRegisterSource.DUTRawRegisterSource.actual_read_contract view false.
 have [Select1 Select2]:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.actual_selection view false.
 rewrite Select1 in Read1. rewrite Select2 in Read2.
 unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 in Read1.
 unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 in Read2.
 rewrite PC Plain in Read1. rewrite Imm Plain in Read2.
 split.
 - rewrite Read1. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width; exact(size_extract _ _ _).
 - intro Register. rewrite Read2 Register. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width; exact(size_extract _ _ _).
Qed.
Theorem same_owner_register_indices choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner f :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists issue_store enqueue source_store ex1 wb1 ex2 wb2,
 stores owner=Some issue_store /\ enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source_store /\
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue_store ex1 wb1 ex2 wb2 /\
 EXIssueOperandSelection.EXIssueOperandSelection.selected_writer issue_store false ex1 wb1 /\
 EXIssueOperandSelection.EXIssueOperandSelection.selected_writer issue_store true ex2 wb2 /\
 (is_zero(Store.acc(50659%num)source_store)=true ->
 Store.acc(8103%num)issue_store=[::false] /\
 Store.acc(8102%num)issue_store=[::DUTBitwiseSourceKinds.DUTBitwiseSourceKinds.immediate f] /\
 Store.acc(8099%num)issue_store=extract 19 15(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 (DUTBitwiseSourceKinds.DUTBitwiseSourceKinds.immediate f=false ->
 Store.acc(8098%num)issue_store=extract 24 20(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 intros Slot Ordinary Active.
 have [issue_store At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
 have [enqueue [source_store [Earlier [Capture Fields]]]]:=CheckerBitwiseOperandSources.CheckerBitwiseOperandSources.recorded_packet choices k states tokens stores History owner issue_store At.
 have Word:=Fields 0(erefl true). have Kind1:=Fields 3(erefl true). have Kind2:=Fields 4(erefl true).
 change(Store.acc(8378%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(3388%num)source_store))in Word.
 change(Store.acc(8103%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc(3349%num)source_store))in Kind1.
 change(Store.acc(8102%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc(3348%num)source_store))in Kind2.
 have [words [Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have [_ [_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite (Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 change(Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source_store)in Instruction.
 have Index1:=Fields 1(erefl true). have Index2:=Fields 2(erefl true).
 change(Store.acc 8099%num issue_store=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 3345%num source_store))in Index1.
 change(Store.acc 8098%num issue_store=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 3344%num source_store))in Index2.
 have Saved:=Capture.
 destruct Capture as [o [i [s [origins [source_view [Prefix [Same Captured]]]]]]]. subst source_store.
 have Pattern:=ReferenceDUTBitwiseFunction.ReferenceDUTBitwiseFunction.reference_pattern view f Ordinary Active.
 rewrite Instruction (ReferenceDUTBitwiseFunction.ReferenceDUTBitwiseFunction.source_word_low source_view)in Pattern.
 have [ex1 [wb1 [ex2 [wb2 [Bits [Selected1 [Selected2 [Left Right]]]]]]]]:=EXIssueOperandSelection.EXIssueOperandSelection.recorded_register_operands choices k states tokens stores History owner issue_store At.
 exists issue_store,enqueue,(ActualRegisterLane.ActualRegisterLane.lane_store source_view),ex1,wb1,ex2,wb2.
 split;first exact At. split;first exact Earlier. split;first exact Saved. split;first exact Instruction.
 split;first exact Bits. split;first exact Selected1. split;first exact Selected2.
 intro Normal.
 have [_ [_ [Raw1 Raw2]]]:=DUTBitwiseSourceKinds.DUTBitwiseSourceKinds.normal_source_kinds source_view f Ordinary Pattern Normal.
 rewrite Raw1 in Kind1. rewrite Raw2 in Kind2.
 change(Store.acc(8103%num)issue_store=[::false])in Kind1.
 have K2:Store.acc(8102%num)issue_store=[::DUTBitwiseSourceKinds.DUTBitwiseSourceKinds.immediate f].
 { rewrite Kind2. destruct(DUTBitwiseSourceKinds.DUTBitwiseSourceKinds.immediate f);reflexivity. }
 split;first exact Kind1. split;first exact K2.
 have [RawIndex1 RawIndex2]:=normal_indices source_view f Ordinary Pattern Normal.
 split.
 - rewrite Index1 RawIndex1 -Instruction. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width; exact(size_extract _ _ _).
 - intro Register. rewrite Index2 (RawIndex2 Register) -Instruction. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width; exact(size_extract _ _ _).
Qed.
Print Assumptions normal_indices.
Print Assumptions same_owner_register_indices.
End CheckerBitwiseRegisterIndices.
