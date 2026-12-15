From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require AUIPCRecordedSpecialOperands EXRecordedALUOperands EXFunctionFUHistory EXFunctionJointHistory EXFunctionHistoryRaw.
Module AUIPCEXPacketOperands.






Theorem same_owner_operands choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 AUIPCInstructionClassDecode.AUIPCInstructionClassDecode.pattern(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 ->
 exists issue enqueue source,
 stores owner=Some issue /\enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 AUIPCInstructionClassDecode.AUIPCInstructionClassDecode.pattern(Store.acc 3388%num source) /\is_zero(Store.acc 50659%num source)=true /\
 Store.acc 8141%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 3387%num source) /\
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 64 /\
 Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=CommitPCContract.CommitPCContract.pc_sign_extension39(Store.acc 8141%num issue) /\
 Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>History Slot Pattern FU.
 have[issue[ex1[wb1[ex2[wb2[At[Flags[Left Right]]]]]]]]:=EXRecordedALUOperands.EXRecordedALUOperands.same_owner_operands choices k states tokens stores History previous inputs view owner Slot.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[Instructions _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have CurrentWord:=Instructions owner Slot. rewrite(Projection owner)At in CurrentWord.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in CurrentWord.
 rewrite CurrentWord in Pattern. apply(proj1(AUIPCSelectedSourceFields.AUIPCSelectedSourceFields.pattern_fit _))in Pattern.
 have EXFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices k states tokens stores History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Slot.
 rewrite At in EXFU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXFU.
 have InputFU:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 0 by rewrite -EXFU FU.
 have[enqueue[source[Earlier[Capture[Raw[Clear[PC[Function[SelectedLeft SelectedRight]]]]]]]]]:=AUIPCRecordedSpecialOperands.AUIPCRecordedSpecialOperands.selected_operands choices k states tokens stores History owner issue ex1 wb1 ex2 wb2 At Pattern InputFU.
 have Observed:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices k states tokens stores History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Slot.
 rewrite At in Observed. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Observed. rewrite Function in Observed.
 have SameImm:DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u(Store.acc 8378%num issue).
 { rewrite CurrentWord /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u_payload(DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 31 12 Logic.eq_refl). reflexivity. }
 exists issue,enqueue,source.
 split;first exact At. split;first exact Earlier. split;first exact Capture. split;first exact Raw. split;first exact Clear. split;first exact PC.
 split;first exact Observed. split;first by rewrite Left SelectedLeft.
 by rewrite Right SelectedRight SameImm.
Qed.
End AUIPCEXPacketOperands.
