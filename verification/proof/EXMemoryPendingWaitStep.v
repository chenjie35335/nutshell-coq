From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryRetainedOrigin EXMemoryRetainedOwnerStable PipelineIncompleteNoFlush DUTLSExecIncomplete DUTLSUResponseRoute DUTLSUOuterCompletionRun DUTLSUCompletionRoute DUTLSUCompletionTokenHold.
Module EXMemoryPendingWaitStep.
Theorem wait_owner_step q choices inputs initial sample samples future k states tokens stores entry labels cache query output before_phase older before_inputs previous phase edge_inputs
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices before_phase older before_inputs previous)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)e id mode :
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num(sample::samples)initial=Some states ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 entry=Some e ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 List.In mode [::0;1;2] ->Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 mode ->
 Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 41741%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=(if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Some id else None) /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=None.
Proof.
 move=> Whole Initialize Along Run History Entry Captured Slot PreviousIncomplete Member Word PF Response.
 have Witness:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_witness _ _ _ _ _ _ _ _ _ _ _ _ _ History e Entry.
 have Reached:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History e Entry.
 have[Flush[EXFlush WBFlush]]:=PipelineIncompleteNoFlush.PipelineIncompleteNoFlush.incomplete_next_no_flush choices before_phase phase older before_inputs previous edge_inputs states before view PreviousIncomplete.
 have[FU[Input[Read[Write Rest]]]]:=EXMemoryRetainedOwnerStable.EXMemoryRetainedOwnerStable.owner_preserves_alignment q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs view e id Initialize Along History Witness Reached Captured Slot Flush.
 have InnerPF:=DUTLSURequestProperties.DUTLSURequestProperties.page_fault_zero view PF.
 have InnerResponse:=DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid view. rewrite Response in InnerResponse.
 have Inner:=DUTLSExecIncomplete.DUTLSExecIncomplete.before_partial_incomplete view mode Member Word InnerPF Read Write InnerResponse.
 have Outer:=@DUTLSUOuterCompletionRun.DUTLSUOuterCompletionRun.incomplete choices inputs initial sample samples future states phase previous edge_inputs view Whole Initialize Along Run PF Read Write Inner.
 have Consume:=DUTLSUCompletionRoute.DUTLSUCompletionRoute.lsu_incomplete_disables_consume view FU Outer.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Valid:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens(EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_tokens _ _ _ _ _ Origin)(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 split;first exact Consume. split;first exact Outer. split.
 - case Reset:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));
   last by unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens;cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token];rewrite Reset.
   have EXFlushZero:is_zero(Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite EXFlush.
   exact(DUTLSUCompletionTokenHold.DUTLSUCompletionTokenHold.incomplete_keeps_same_ex_token view k tokens id Valid Slot FU Outer Reset EXFlushZero).
 - unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. rewrite Consume. cbn[is_zero]. by rewrite andbF.
Qed.
Print Assumptions wait_owner_step.
End EXMemoryPendingWaitStep.
