From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require CheckerBitwiseCompletePacket CSRDestinationCapture CSRInstructionMaskTransport CSRRegisterSourceKindDecode CheckerIssueStoreOrigin CheckerIssueDecodedOperands DUTRawRegisterIndex DUTRawRegisterIndexSemantics EXFunctionJointHistory CheckerBitwiseDestination.
Module CSRControlPacket.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem same_owner_destination choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner op :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 exists issue_store enqueue source_store,
 stores owner=Some issue_store /\ enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source_store /\
 Store.acc 8332%num issue_store=(if is_zero(Store.acc 50659%num source_store)then extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))else zeros 5) /\
 Store.acc 8333%num issue_store=[::is_zero(Store.acc 50659%num source_store)].
Proof.
 move=> Slot Class Pattern.
 have [issue_store At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
 have [enqueue[source_store[Earlier[Capture[Word[RD[WEN[Function FU]]]]]]]]:=CheckerBitwiseCompletePacket.CheckerBitwiseCompletePacket.recorded_fields choices k states tokens stores History owner issue_store At.
 have [words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have [_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite(Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 have Saved:=Capture.
 destruct Capture as[o[i[s[origins[source_view[Prefix[Same Captured]]]]]]]. subst source_store.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store source_view))in Instruction.
 have SourcePattern:CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)).
 { have WordPattern:=Pattern. rewrite Instruction in WordPattern.
   exact(proj1(CSRInstructionMaskTransport.CSRInstructionMaskTransport.checker_pattern op _)WordPattern). }
 have Destination:=CSRDestinationCapture.CSRDestinationCapture.actual_destination source_view op Class SourcePattern.
 have Enable:=CSRDestinationCapture.CSRDestinationCapture.capture_write_enable source_view op Class SourcePattern.
 have Field:extract 11 7(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view))=extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite Instruction. unfold DUTRawRegisterSource.DUTRawRegisterSource.instruction_word,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
   rewrite(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 11 7 (erefl true:11<32)) (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 source_view) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 11 7 (erefl true:11<64)). reflexivity. }
 rewrite Destination CheckerBitwiseDestination.CheckerBitwiseDestination.fit_destination Field in RD. rewrite Enable CheckerBitwiseDestination.CheckerBitwiseDestination.fit_bit in WEN.
 exists issue_store,enqueue,(ActualRegisterLane.ActualRegisterLane.lane_store source_view).
 exact(conj At(conj Earlier(conj Saved(conj Instruction(conj RD WEN))))).
Qed.
Print Assumptions same_owner_destination.
End CSRControlPacket.
