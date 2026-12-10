From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTBitwiseFunctionBindings ReferenceRFStandardSourceGuards ReferenceRFBitwiseInstruction DUTRawRegisterSource DecoderMaskSelectedLow.
From NutProof Require DUTBitwiseFunctionSelection CheckerIssueDecodedOperands DUTQueueNoSecondCapture.
Module ReferenceDUTBitwiseFunction.
Lemma reference_pattern {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 andB(low 32(Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)))(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.mask32(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected f))=
 DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.literal32(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected f).
Proof.
 intros Ordinary Active. have Member:=ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary_member f.
 have [MB [MS [LB LS]]]:=proj1(List.Forall_forall _ _)ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.facts _ Member.
 have MaskSize:size(zext(32-ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.mask_width(ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.row f))(ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.mask_bits(ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.row f)))=32.
 { rewrite size_zext MS. exact(subnKC MB). }
 have LiteralSize:size(zext(32-ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.literal_width(ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.row f))(ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.literal_bits(ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.row f)))=32.
 { rewrite size_zext LS. exact(subnKC LB). }
 have Match:=DecoderMaskSelectedLow.DecoderMaskSelectedLow.selected_mask_low choices phase [::] _ _
 (ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.mask_id(ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.row f))
 (ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.guard_id(ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.row f)) (14936%num)32 32
 (ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.mask_width(ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.row f))
 (ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.mask_bits(ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.row f))
 (ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.literal_width(ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.row f))
 (ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.literal_bits(ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.row f))
 Logic.eq_refl MB MS LB LS (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)
 (ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.node_equation view _ _ _ Member (or_introl Logic.eq_refl))
 (ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.node_equation view _ _ _ Member (or_intror(or_introl Logic.eq_refl)))ltac:(by rewrite ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.guard_identity).
 have KeepMask:=low_size(zext(32-ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.mask_width(ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.row f))(ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.mask_bits(ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.row f))). rewrite MaskSize in KeepMask.
 have KeepLiteral:=low_size(zext(32-ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.literal_width(ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.row f))(ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.literal_bits(ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.row f))). rewrite LiteralSize in KeepLiteral.
 have [_ [_ Normalize]]:=ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.active_instruction f view Active.
 rewrite Normalize (low_low _ (leqnn 32)) KeepMask KeepLiteral in Match.
 have [Mask Literal]:=DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.reference_pattern f Ordinary.
 by rewrite -Mask -Literal in Match.
Qed.
Lemma source_word_low {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 low 32(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=
 low 32(Store.acc(48390%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 unfold DUTRawRegisterSource.DUTRawRegisterSource.instruction_word,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
 rewrite MscratchInstructionFields.MscratchInstructionFields.checker_expression_low (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view).
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent 64 _) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite (low_low _ (erefl true : 32<=64)) (low_low _ (leqnn 32)). reflexivity.
Qed.
Theorem same_owner_function_fields choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) owner f :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists issue_store enqueue source_store,
 stores owner=Some issue_store /\ enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source_store /\
 Store.acc(49908%num)source_store=(if is_zero(Store.acc(50659%num)source_store) then from_nat 7(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.code f) else from_nat 7 0) /\
 Store.acc(49909%num)source_store=(if is_zero(Store.acc(50659%num)source_store) then from_nat 3 0 else from_nat 3 3).
Proof.
 intros Slot Ordinary Active.
 have [issue_store [enqueue [second [source_store [At [Earlier [Capture [Instruction Indices]]]]]]]]:=
 CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_same_owner_indices choices k states tokens stores History _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) owner Slot.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Capture. subst second.
 have Saved:=Capture.
 destruct Capture as [o [i [s [origins [source_view [Prefix [Same Captured]]]]]]]. subst source_store.
 have Pattern:=reference_pattern view f Ordinary Active.
 rewrite Instruction (source_word_low source_view) in Pattern.
 have [Function FU]:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.complete_fields source_view f Ordinary Pattern.
 exists issue_store,enqueue,(ActualRegisterLane.ActualRegisterLane.lane_store source_view).
 split;first exact At. split;first exact Earlier. split;first exact Saved.
 split;first exact Instruction. exact(conj Function FU).
Qed.
Print Assumptions same_owner_function_fields.
End ReferenceDUTBitwiseFunction.
