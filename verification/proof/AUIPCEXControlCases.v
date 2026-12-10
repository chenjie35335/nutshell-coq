From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require AUIPCCaptureControlCases AUIPCSelectedSourceFields EXFunctionPacketOrigin CheckerBitwiseCompletePacket EXFunctionFUHistory EXFunctionJointHistory EXFunctionHistoryRaw EXWriteEnableHistory.
Module AUIPCEXControlCases.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module D:=AUIPCInstructionClassDecode.AUIPCInstructionClassDecode.
Theorem same_owner_controls choices k states tokens stores previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 D.pattern(Store.acc 7678%num(L.lane_store view)) ->
 exists issue enqueue source,
 stores owner=Some issue /\enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 D.pattern(Store.acc 3388%num source) /\
 Store.acc 7967%num(L.lane_store view)=(if is_zero(Store.acc 50659%num source)then from_nat 3 0 else from_nat 3 3) /\
 Store.acc 41617%num(L.lane_store view)=(if is_zero(Store.acc 50659%num source)then from_nat 7 64 else from_nat 7 0) /\
 (is_zero(Store.acc 50659%num source)=false ->Store.acc 7963%num(L.lane_store view)=[::false]).
Proof.
 move=>History Slot Pattern.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store _ _ _ _ _ History owner Slot.
 have[enqueue[source[Earlier[Capture[Word[RD[WEN[Function FU]]]]]]]]:=CheckerBitwiseCompletePacket.CheckerBitwiseCompletePacket.recorded_fields _ _ _ _ _ History owner issue At.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection _ _ _ _ _ History.
 have[Instructions _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence _ _ _ _ _ Words _(V.view_root view).
 have CurrentWord:=Instructions owner Slot. rewrite(Projection owner)At in CurrentWord.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in CurrentWord.
 rewrite CurrentWord Word P.fit_idempotent in Pattern.
 apply(proj1(AUIPCSelectedSourceFields.AUIPCSelectedSourceFields.pattern_fit _))in Pattern.
 have Saved:=Capture.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Event]]]]]]]. subst source.
 have[RawFunction[RawFU RawWEN]]:=AUIPCCaptureControlCases.AUIPCCaptureControlCases.actual_controls capture Pattern.
 rewrite RawFU in FU. rewrite RawFunction in Function.
 have EXFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu _ _ _ _ _ History _(V.view_root view)owner Slot.
 rewrite At in EXFU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXFU. rewrite FU in EXFU.
 have EXFunction:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices k states tokens stores History(V.view_state view)(V.view_root view)owner Slot.
 rewrite At in EXFunction. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXFunction. rewrite Function in EXFunction.
 have FUValue:Store.acc 7967%num(L.lane_store view)=(if is_zero(Store.acc 50659%num(L.lane_store capture))then from_nat 3 0 else from_nat 3 3).
 { rewrite EXFU. case:(is_zero(Store.acc 50659%num(L.lane_store capture)));reflexivity. }
 have FunctionValue:Store.acc 41617%num(L.lane_store view)=(if is_zero(Store.acc 50659%num(L.lane_store capture))then from_nat 7 64 else from_nat 7 0).
 { rewrite EXFunction. case:(is_zero(Store.acc 50659%num(L.lane_store capture)));reflexivity. }
 exists issue,enqueue,(L.lane_store capture).
 split;first exact At. split;first exact Earlier. split;first exact Saved. split;first exact Pattern. split;first exact FUValue. split;first exact FunctionValue.
 move=>Fault. rewrite(RawWEN Fault)in WEN.
 have EXWEN:=EXWriteEnableHistory.EXWriteEnableHistory.same_issue_history_write_enable choices k states tokens stores History(V.view_state view)(V.view_root view)owner Slot.
 rewrite At in EXWEN. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXWEN. by rewrite WEN in EXWEN.
Qed.
End AUIPCEXControlCases.
