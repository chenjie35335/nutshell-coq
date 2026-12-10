From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryRetainedOrigin EXMemoryRetainedOwnerStable PipelineEmptyWBTokenNoFlush DUTLSExecIncomplete DUTLSUResponseRoute DUTLSUOuterCompletionRun DUTLSUCompletionRoute DUTLSUCompletionTokenHold DUTLSExecPartialCompletion DUTLSExecPartialResponse DUTLSUResetEquality.
Module EXMemoryPendingPartialControlStep.
Theorem owned_partial_response q choices inputs initial sample samples future k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)e id :
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num(sample::samples)initial=Some states ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 entry=Some e ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=None ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 41741%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=(if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Some id else None) /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=None /\
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=(if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 2 3 else from_nat 2 0).
Proof.
 move=> Whole Initialize Along Run History Entry Captured Slot WBEmpty Word Partial PF Response.
 have Witness:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_witness _ _ _ _ _ _ _ _ _ _ _ _ _ History e Entry.
 have Reached:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History e Entry.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Valid:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens(EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_tokens _ _ _ _ _ Origin)(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have[Flush[EXFlush WBFlush]]:=PipelineEmptyWBTokenNoFlush.PipelineEmptyWBTokenNoFlush.no_wb_token_no_flush view tokens Valid WBEmpty.
 have[FU[Input[Read[Write Rest]]]]:=EXMemoryRetainedOwnerStable.EXMemoryRetainedOwnerStable.owner_preserves_alignment q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs view e id Initialize Along History Witness Reached Captured Slot Flush.
 have InnerPF:=DUTLSURequestProperties.DUTLSURequestProperties.page_fault_zero view PF.
 have InnerResponse:is_zero(Store.acc 44946%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid.
 have Inner:=DUTLSExecPartialCompletion.DUTLSExecPartialCompletion.partial_response_stalls view Word Partial InnerPF Read Write.
 have Outer:=@DUTLSUOuterCompletionRun.DUTLSUOuterCompletionRun.incomplete choices inputs initial sample samples future states phase previous edge_inputs view Whole Initialize Along Run PF Read Write Inner.
 have Consume:=DUTLSUCompletionRoute.DUTLSUCompletionRoute.lsu_incomplete_disables_consume view FU Outer.
 split;first exact Consume. split;first exact Outer. split.
 - case Reset:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));
   last by unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens;cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token];rewrite Reset.
   have EXFlushZero:is_zero(Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite EXFlush.
   exact(DUTLSUCompletionTokenHold.DUTLSUCompletionTokenHold.incomplete_keeps_same_ex_token view k tokens id Valid Slot FU Outer Reset EXFlushZero).
 - split.
   + unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. rewrite Consume. cbn[is_zero]. by rewrite andbF.
   + have Next:=DUTLSExecPartialResponse.DUTLSExecPartialResponse.partial_response_next view Word Partial InnerResponse.
     rewrite(DUTLSUResetEquality.DUTLSUResetEquality.same_reset view)in Next. exact Next.
Qed.
Print Assumptions owned_partial_response.
End EXMemoryPendingPartialControlStep.
