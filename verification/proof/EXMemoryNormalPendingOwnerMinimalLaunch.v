From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryNormalPendingOwnerMinimalCompletion DUTLSUInnerLaunchSource DUTMemoryRequestReportCapture EXMemoryPendingBackendQuiet DUTMemoryLegalRequestOrigin DUTLSURequestProperties DUTLSExecIncomplete.
Module EXMemoryNormalPendingOwnerMinimalLaunch.
Theorem launch_enters_owned q choices inputs initial sample samples future k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states):
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some states ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 ->
 is_zero(Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 exists e id,EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry=Some e /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=Some id /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=None.
Proof.
 move=> Whole Initialize Along Run History NoTrap RawReset Reset Flow Word Busy.
 have Request:=DUTLSUInnerLaunchSource.DUTLSUInnerLaunchSource.next_busy_has_request view Word Busy.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Idle:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.reached_idle choices inputs initial k(ActualRegisterLane.ActualRegisterLane.lane_store view)Initialize Along Reached.
 have Valid:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.actual_validity q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output phase previous edge_inputs view History.
 have[id Slot]:=DUTLSURequestOwner.DUTLSURequestOwner.idle_request_has_ex_owner view tokens Valid Idle Request.
 have Input:=DUTLSURequestProperties.DUTLSURequestProperties.idle_request_input view Idle Request.
 have ActiveInput:is_zero(Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Input.
 have Flush:=DUTLSUInputNoFlush.DUTLSUInputNoFlush.active_input_no_flush choices phase previous edge_inputs states view ActiveInput.
 have Live:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.slot_live view tokens id Valid Slot.
 have PF:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.page_fault_clear view Live Flush NoTrap.
 have[Read Write]:=DUTLSURequestProperties.DUTLSURequestProperties.request_implies_aligned view Request.
 have FU:=DUTMemoryLegalRequestOrigin.DUTMemoryLegalRequestOrigin.idle_request_fu_one view Idle Request.
 have[_[_[NoCPU _]]]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.idle_stage _ _ _ _ _ _ Flow)Word.
 have Backend:=EXMemoryPendingBackendQuiet.EXMemoryPendingBackendQuiet.no_cpu_credit_backend_false q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output phase previous edge_inputs view History NoCPU.
 have Response:Store.acc 44946%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { rewrite(DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid view). exact Backend. }
 have InnerPF:=DUTLSURequestProperties.DUTLSURequestProperties.page_fault_zero view PF.
 have Inner:=DUTLSExecIncomplete.DUTLSExecIncomplete.before_partial_incomplete view 0(or_introl erefl)Word InnerPF Read Write Response.
 have[NextEX NextWB]:=EXMemoryNormalPendingOwnerMinimalCompletion.EXMemoryNormalPendingOwnerMinimalCompletion.incomplete_keeps_owner q choices inputs initial sample samples future k states tokens stores entry labels cache query output phase previous edge_inputs view id Whole Initialize Along Run History RawReset Reset Slot FU Flush PF Read Write Inner.
 have Capture:=DUTMemoryRequestReportCapture.DUTMemoryRequestReportCapture.request_has_capture view Request.
 case R:(is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Capture.
 - have W:is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
   { case Bit:(is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Capture;last exact Bit. discriminate Capture. }
   exists(EXMemoryReportJointHistory.EXMemoryReportJointHistory.Capture k true(ActualRegisterLane.ActualRegisterLane.lane_store view)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)),id.
   split;first by unfold EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance;rewrite RawReset R W.
   exact(conj Slot(conj NextEX NextWB)).
 - exists(EXMemoryReportJointHistory.EXMemoryReportJointHistory.Capture k false(ActualRegisterLane.ActualRegisterLane.lane_store view)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)),id.
   split;first by unfold EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance;rewrite RawReset R.
   exact(conj Slot(conj NextEX NextWB)).
Qed.
Print Assumptions launch_enters_owned.
End EXMemoryNormalPendingOwnerMinimalLaunch.
