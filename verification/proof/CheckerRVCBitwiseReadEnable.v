From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CheckerBitwiseRegisterReadAgreement CheckerBitwiseRegisterIndices DUTQueueControlOriginIssue DUTQueueControlCaptureInput DUTBitwiseDestinationPorts CheckerBitwiseOperandSources ReferenceDUTBitwiseFunction DUTBitwiseSourceKinds EXIssueOperandSelection DUTBitwiseImmediateI DUTDecodedInstructionSources.
From NutProof Require CheckerBitwiseReadEnable CheckerRVCBitwiseReadAgreement ReferenceDUTRVCBitwiseFunction DUTRVCBitwiseDestination.
Module CheckerRVCBitwiseReadEnable.
Theorem same_owner_enabled_fields choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner f :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists issue_store enqueue source_store ex1 wb1 ex2 wb2,
 stores owner=Some issue_store /\ enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source_store /\
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue_store ex1 wb1 ex2 wb2 /\
 EXIssueOperandSelection.EXIssueOperandSelection.selected_writer issue_store false ex1 wb1 /\
 EXIssueOperandSelection.EXIssueOperandSelection.selected_writer issue_store true ex2 wb2 /\
 Store.acc 8333%num issue_store=[::is_zero(Store.acc 50659%num source_store)] /\
 (is_zero(Store.acc(50659%num)source_store)=true ->
 Store.acc(8103%num)issue_store=[::false] /\
 Store.acc(8102%num)issue_store=[::DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.immediate f] /\
 Store.acc(8099%num)issue_store=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7 /\
 Store.acc(8098%num)issue_store=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))4 2).
Proof.
 intros Slot Ordinary Active.
 have [issue_store At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
 have [enqueue [source_store [Earlier [Capture [Fields WEN]]]]]:=CheckerBitwiseReadEnable.CheckerBitwiseReadEnable.recorded_packet choices k states tokens stores History owner issue_store At.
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
 have Pattern:=ReferenceDUTRVCBitwiseFunction.ReferenceDUTRVCBitwiseFunction.reference_pattern view f Ordinary Active.
 rewrite Instruction (ReferenceDUTBitwiseFunction.ReferenceDUTBitwiseFunction.source_word_low source_view)in Pattern.
 have [ex1 [wb1 [ex2 [wb2 [Bits [Selected1 [Selected2 [Left Right]]]]]]]]:=EXIssueOperandSelection.EXIssueOperandSelection.recorded_register_operands choices k states tokens stores History owner issue_store At.
 exists issue_store,enqueue,(ActualRegisterLane.ActualRegisterLane.lane_store source_view),ex1,wb1,ex2,wb2.
 split;first exact At. split;first exact Earlier. split;first exact Saved. split;first exact Instruction.
 split;first exact Bits. split;first exact Selected1. split;first exact Selected2.
 have Enable:=DUTRVCBitwiseDestination.DUTRVCBitwiseDestination.actual_write_port source_view f Ordinary Pattern.
 rewrite Enable in WEN.
 have WENValue:Store.acc 8333%num issue_store=[::is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view))].
 { rewrite WEN. destruct(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)));reflexivity. }
 split;first exact WENValue.
 intro Normal.
 have [_ [_ [Raw1 Raw2]]]:=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.normal_source_kinds source_view f Ordinary Pattern Normal.
 rewrite Raw1 in Kind1. rewrite Raw2 in Kind2.
 change(Store.acc(8103%num)issue_store=[::false])in Kind1.
 have K2:Store.acc(8102%num)issue_store=[::DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.immediate f].
 { rewrite Kind2. destruct(DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.immediate f);reflexivity. }
 split;first exact Kind1. split;first exact K2.
 have [RawIndex1 RawIndex2]:=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.normal_indices source_view f Ordinary Pattern Normal.
 split.
 - rewrite Index1 RawIndex1 -Instruction. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width; unfold DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index,DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.prime;by rewrite size_cat size_from_nat.
 - rewrite Index2 RawIndex2 -Instruction. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width; unfold DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index,DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.prime;by rewrite size_cat size_from_nat.
Qed.
Theorem same_owner_enabled_register_agreement choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)current_older current_inputs
 (current:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)current_older current_inputs states)owner f:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store current))=false ->
 exists issue_store cycle older inputs0 states0 inputs1 past_tokens past_stores
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older inputs0 states0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states0 inputs1 states) enqueue source_store,
 stores owner=Some issue_store /\k=cycle.+1 /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states0 past_tokens past_stores /\
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true /\
 enqueue<owner /\DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 (RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before) ->
 Store.acc 8333%num issue_store=[::true] ->
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8326%num issue_store)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.left f)(ActualRegisterLane.ActualRegisterLane.lane_store current)) /\
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8325%num issue_store)=ReferenceRFBitwiseData.ReferenceRFBitwiseData.right_value f(ActualRegisterLane.ActualRegisterLane.lane_store current)).
Proof.
 move=>Slot Ordinary Active.
 have[issue[cycle[older[inputs0[states0[inputs1[past_tokens[past_stores[before[after[At[Cycle[Past[Reset Reads]]]]]]]]]]]]]]:=RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.preceding_relation_indexed_reads choices k states tokens stores History current_older current_inputs current owner Slot.
 have[issue2[enqueue[source[ex1[wb1[ex2[wb2[At2[Earlier[Capture[Word[Flags[Writer1[Writer2 Rest]]]]]]]]]]]]]]:=same_owner_enabled_fields choices k states tokens stores History current owner f Slot Ordinary Active.
 destruct Rest as[Enable Fields].
 rewrite At in At2. injection At2 as Equal. subst issue2.
 exists issue,cycle,older,inputs0,states0,inputs1,past_tokens,past_stores,before,after,enqueue,source.
 split;first exact At. split;first exact Cycle. split;first exact Past. split;first exact Reset. split;first exact Earlier. split;first exact Capture.
 move=>Previous Write.
 have Normal:is_zero(Store.acc 50659%num source)=true.
 { rewrite Write in Enable. destruct(is_zero(Store.acc 50659%num source));first reflexivity. discriminate Enable. }
 have[K1[K2[Index1 Index2]]]:=Fields Normal.
 have[LRef RRef]:=CheckerRVCBitwiseReadAgreement.CheckerRVCBitwiseReadAgreement.compressed_reads current f Ordinary Active.
 have LRead:=Reads Previous false K1.
 change(Store.acc 8326%num issue=Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 8099%num issue)))(ActualRegisterLane.ActualRegisterLane.lane_store current))in LRead.
 rewrite Index1 in LRead. split.
 - rewrite LRead LRef ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - change(Store.acc 8102%num issue=[::false])in K2.
   have RRead:=Reads Previous true K2.
   change(Store.acc 8325%num issue=Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 8098%num issue)))(ActualRegisterLane.ActualRegisterLane.lane_store current))in RRead.
   rewrite Index2 in RRead. rewrite RRead RRef. reflexivity.
Qed.

Print Assumptions same_owner_enabled_register_agreement.
End CheckerRVCBitwiseReadEnable.
