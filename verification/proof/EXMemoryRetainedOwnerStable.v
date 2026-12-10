From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryRequestPipelineTrace EXMemoryRequestPipelineOwner EXIssuePayloadHistory EXFunctionFUHistory DUTLSUInputLive DUTLSUIdleInputsStable DUTLSURequestProperties DUTMemoryReportRequestOwner.
Module EXMemoryRetainedOwnerStable.
Theorem owner_preserves_alignment q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)e id :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed choices stores e ->DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e) ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 /\
 Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 44954%num(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e)=Store.acc 44954%num(ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 Store.acc 44957%num(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e)=Store.acc 44957%num(ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 Store.acc 44959%num(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e)=Store.acc 44959%num(ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 Store.acc 44941%num(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e)=Store.acc 44941%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Initialize Along History Witness Reached Captured Slot Flush.
 have PastIdle:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.reached_idle _ _ _ _ _ Initialize Along Reached.
 destruct Witness as[older[pinputs[pstates[ptokens[pstores[pview[PastOrigin[Source[Token[Maps Gate]]]]]]]]]].
 rewrite Source in PastIdle.
 have PSlot:EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token ptokens=Some id by rewrite -Token.
 have Selected:(~~is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store pview)) || ~~is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store pview)))=true.
 { destruct Gate as[Normal[[Write Read]|[Write[Read Store]]]];rewrite Source in Read;first by rewrite Read.
   rewrite Source in Store. by rewrite Read Store. }
 have PastActive:=DUTMemoryReportRequestOwner.DUTMemoryReportRequestOwner.capture_has_request pview Selected.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Bound:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_ex_bound _ _ _ _ _ _ PastOrigin PSlot.
 have[issue PastAt]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store _ _ _ _ _ PastOrigin id PSlot.
 have At:stores id=Some issue by rewrite(Maps id Bound)PastAt.
 have[_ PFunc]:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_raw_functions _ _ _ _ _ PastOrigin(ActualFlatEdgeView.ActualFlatEdgeView.view_state pview)(ActualFlatEdgeView.ActualFlatEdgeView.view_root pview)id PSlot.
 have[_ Func]:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_raw_functions _ _ _ _ _ Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)id Slot.
 rewrite PastAt in PFunc. rewrite At in Func. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in PFunc,Func.
 have PFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu _ _ _ _ _ PastOrigin(ActualFlatEdgeView.ActualFlatEdgeView.view_state pview)(ActualFlatEdgeView.ActualFlatEdgeView.view_root pview)id PSlot.
 have FU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu _ _ _ _ _ Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)id Slot.
 rewrite PastAt in PFU. rewrite At in FU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in PFU,FU.
 have POne:=DUTMemoryLegalRequestOrigin.DUTMemoryLegalRequestOrigin.idle_request_fu_one pview PastIdle PastActive.
 have One:Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 by rewrite FU -PFU.
 have PPayload:=EXIssuePayloadHistory.EXIssuePayloadHistory.same_issue_history_payload _ _ _ _ _ PastOrigin(ActualFlatEdgeView.ActualFlatEdgeView.view_state pview)(ActualFlatEdgeView.ActualFlatEdgeView.view_root pview).
 have CurrentPayload:=EXIssuePayloadHistory.EXIssuePayloadHistory.same_issue_history_payload _ _ _ _ _ Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have PSource:=PPayload 2(erefl true)id PSlot. have CurrentSource:=CurrentPayload 2(erefl true)id Slot.
 have PImmediate:=PPayload 1(erefl true)id PSlot. have CurrentImmediate:=CurrentPayload 1(erefl true)id Slot.
 cbn[EXIssuePayloadHistory.EXIssuePayloadHistory.sink EXIssuePayloadHistory.EXIssuePayloadHistory.source EXIssuePayloadHistory.EXIssuePayloadHistory.width]in PSource,CurrentSource,PImmediate,CurrentImmediate.
 rewrite PastAt in PSource,PImmediate. rewrite At in CurrentSource,CurrentImmediate.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in PSource,CurrentSource,PImmediate,CurrentImmediate.
 have EqualSource:Store.acc 7574%num(ActualRegisterLane.ActualRegisterLane.lane_store pview)=Store.acc 7574%num(ActualRegisterLane.ActualRegisterLane.lane_store view) by rewrite PSource CurrentSource.
 have EqualImmediate:Store.acc 7570%num(ActualRegisterLane.ActualRegisterLane.lane_store pview)=Store.acc 7570%num(ActualRegisterLane.ActualRegisterLane.lane_store view) by rewrite PImmediate CurrentImmediate.
 have EqualFunction:Store.acc 7966%num(ActualRegisterLane.ActualRegisterLane.lane_store pview)=Store.acc 7966%num(ActualRegisterLane.ActualRegisterLane.lane_store view) by rewrite PFunc Func.
 have Valid:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens(EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_tokens _ _ _ _ _ Origin)(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Input:=DUTLSUInputLive.DUTLSUInputLive.same_slot_is_lsu_input choices phase previous edge_inputs states view tokens id Valid Slot One Flush.
 have PInput:=DUTLSURequestProperties.DUTLSURequestProperties.idle_request_input pview PastIdle PastActive.
 have EqualInput:Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store pview)=Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view)by rewrite PInput Input.
 have Current:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Idle:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.reached_idle _ _ _ _ _ Initialize Along Current.
 have[EqualF[EqualA[EqualV EqualM]]]:=DUTLSUIdleInputsStable.DUTLSUIdleInputsStable.same_payload_same_inner_inputs pview view PastIdle Idle EqualSource EqualImmediate EqualFunction EqualInput.
 have[ReadSame WriteSame]:=DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.same_inputs_same_misalignment pview view EqualV EqualF EqualA EqualM.
 have[Read Write]:=DUTLSURequestProperties.DUTLSURequestProperties.request_implies_aligned pview PastActive.
 split;first exact One. split;first exact Input.
 split;first by rewrite -ReadSame. split;first by rewrite -WriteSame.
 split;first by rewrite Source. split;first by rewrite Source. split;first by rewrite Source. by rewrite Source.
Qed.
Print Assumptions owner_preserves_alignment.
End EXMemoryRetainedOwnerStable.
