From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTMemoryStoreNoWriteEnableRaw EXFunctionIssueWitness DUTQueueControlOriginIssue DUTQueueControlCaptureInput DUTQueueFUFunctionOriginIssue DUTQueueNoSecondCapture DUTRawRegisterIndex EXWriteEnableHistory.
Module DUTMemoryStoreNoWriteEnable.
Theorem recorded_store_no_write choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue:
 stores owner=Some issue ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 8378%num issue) ->
 Store.acc 8333%num issue=[::false].
Proof.
 move=> At[code[Bound Pattern]].
 have[packet_origins[_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have[older[inputs[past[origins[view[Past[Same Capture]]]]]]]:=Witness owner issue At.
 have[enqueue[second[source[Source[Earlier[Event Fields]]]]]]:=DUTQueueControlOriginIssue.DUTQueueControlOriginIssue.issue_control_capture choices owner older inputs past origins view Past ltac:(rewrite -Same;exact Capture).
 have[slot[SlotBound[Index[Word[Function FU]]]]]:=DUTQueueFUFunctionOriginIssue.DUTQueueFUFunctionOriginIssue.same_origin_instruction_function_fu choices owner older inputs past origins view Past.
 have Tail:to_nat(Store.acc 312%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=slot by rewrite Index;exact(@to_nat_from_nat_bounded 2 slot SlotBound).
 rewrite Tail in Source. rewrite Source in Word.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first choices enqueue second source Event. subst second.
 have WEN:=Fields 1(erefl true).
 destruct Event as[source_previous[source_inputs[source_states[source_origins[source_view[SourceHistory[SourceSame Selected]]]]]]]. subst source.
 have IssueWord:Store.acc 8378%num issue=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)).
 { rewrite Same. exact Word. }
 have Raw:=DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 source_view.
 have RawPattern:MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern code(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)).
 { rewrite IssueWord Raw ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in Pattern.
   unfold MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern in Pattern |- *.
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:32<=64))in Pattern. exact Pattern. }
 have Ordinary:MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)) by exists code;exact(conj Bound RawPattern).
 have Disabled:=DUTMemoryStoreNoWriteEnableRaw.DUTMemoryStoreNoWriteEnableRaw.raw_store_no_write source_view Ordinary.
 change(Store.acc 8097%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3343%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)))in WEN.
 have InputWEN:=DUTQueueControlCaptureInput.DUTQueueControlCaptureInput.actual_capture_input view 1 ltac:(right;left;reflexivity).
 change(Store.acc 8333%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8097%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in InputWEN.
 rewrite Same InputWEN WEN Disabled. reflexivity.
Qed.
Theorem same_history_ex_store_no_write choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)older inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states)owner issue:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->stores owner=Some issue ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 8378%num issue) ->
 Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Slot At Pattern.
 have Disabled:=recorded_store_no_write choices k states tokens stores History owner issue At Pattern.
 have Current:=EXWriteEnableHistory.EXWriteEnableHistory.same_issue_history_write_enable choices k states tokens stores History _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Slot.
 rewrite At in Current.
 change(Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8333%num issue))in Current.
 rewrite Current Disabled. reflexivity.
Qed.
Print Assumptions recorded_store_no_write.
Print Assumptions same_history_ex_store_no_write.
End DUTMemoryStoreNoWriteEnable.
