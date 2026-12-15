From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MemoryWidthRequestFormatData EXIssuePayloadHistory EXFunctionFUHistory EXFunctionIssueWitness DUTQueueFUInput ALUWritebackPipelineContracts.
From NutProof Require DUTLSUInputFUClass DUTLSULegalInputRun DUTLSURequestProperties DUTMemoryReachedView DUTMemoryReportDataOwnerStep DUTMemoryReportDataZeroSelected DUTMemoryReportRequestOwner EXMemoryReportJointWitness.
Module EXMemoryCapturedFormatData.
Local Lemma reached_outer_idle choices inputs initial id source :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source ->
 Store.acc 44938%num source=[::false;false;false].
Proof.
 intros Initialize Along Reached.
 destruct(DUTMemoryReachedView.DUTMemoryReachedView.reached_actual_view choices initial _ id source Reached)
 as[sample[rest[suffix[final[phase[previous[edge_inputs[view[Parts[Run Same]]]]]]]]]].
 have[state[Root Idle]]:=DUTLSULegalInputRun.DUTLSULegalInputRun.execute_idle choices inputs initial sample rest suffix final Parts Initialize Along Run.
 have Actual:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Actual. inversion Actual;subst state.
 rewrite Same. exact Idle.
Qed.
Theorem witnessed_format_data choices inputs initial stores e owner issue a b:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed choices stores e ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e) ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some owner ->stores owner=Some issue ->
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width true(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e)=from_nat 7(DUTMemoryReportWidthMap.DUTMemoryReportWidthMap.bits_width a b) ->
 Store.acc 8337%num issue=from_nat 3 1 /\ DUTMemoryReportDataOwnerStep.DUTMemoryReportDataOwnerStep.captured_data e=DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.format a b(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8325%num issue)).
Proof.
 move=> Initialize Along Witness Reached Slot Recorded Width.
 have Bound:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed_token_bound choices stores e owner Witness Slot.
 have IdleSource:=reached_outer_idle choices inputs initial _ _ Initialize Along Reached.
 destruct Witness as[older[edge_inputs[past[ptokens[origin[view[Origin[Same[Token[Maps Gate]]]]]]]]]].
 have Idle:Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3 by rewrite -Same;exact IdleSource.
 have EX:EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token ptokens=Some owner by rewrite -Token;exact Slot.
 have At:origin owner=Some issue by rewrite -(Maps owner Bound);exact Recorded.
 have Capture:(~~is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view))||~~is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=true.
 { rewrite -Same. destruct Gate as[Reset[[Kind Read]|[Kind[Read Write]]]].
   - by rewrite Read.
   - by rewrite Write orbT. }
 have Request:=DUTMemoryReportRequestOwner.DUTMemoryReportRequestOwner.capture_has_request view Capture.
 have Input:=DUTLSURequestProperties.DUTLSURequestProperties.idle_request_input view Idle Request.
 have Active:is_zero(Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Input.
 have FU:=DUTLSUInputFUClass.DUTLSUInputFUClass.input_active_fu_one choices _ _ _ _ view Active.
 have SameFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu _ _ _ _ _ Origin _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) owner EX.
 rewrite At in SameFU.
 change(Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue))in SameFU.
 have[issue_origins[_ IssueWitness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources _ _ _ _ _ Origin.
 have[issue_previous[issue_inputs[issue_states[issue_prior[issue_view[IssueHistory[IssueSame IssueCapture]]]]]]]:=IssueWitness owner issue At.
 have IssueFU:Store.acc 8337%num issue=from_nat 3 1.
 { rewrite FU in SameFU. rewrite IssueSame in SameFU |- *.
   rewrite(DUTQueueFUInput.DUTQueueFUInput.function_input issue_view)in SameFU |- *.
   rewrite ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in SameFU. symmetry. exact SameFU. }
 have Payload:=EXIssuePayloadHistory.EXIssuePayloadHistory.same_issue_history_payload _ _ _ _ _ Origin _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view)3(erefl true)owner EX.
 rewrite At in Payload.
 change(Store.acc 7572%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8325%num issue))in Payload.
 have WidthSource:DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width true(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(DUTMemoryReportWidthMap.DUTMemoryReportWidthMap.bits_width a b) by rewrite -Same;exact Width.
 have Data:=MemoryWidthRequestFormatData.MemoryWidthRequestFormatData.width_format_data view a b Idle WidthSource.
 split;first exact IssueFU.
 unfold DUTMemoryReportDataOwnerStep.DUTMemoryReportDataOwnerStep.captured_data.
 rewrite Same Data Payload /DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.format !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent. reflexivity.
Qed.
Print Assumptions witnessed_format_data.
End EXMemoryCapturedFormatData.
