From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryNormalPendingOwnerMinimalCompletion EXMemoryPendingWaitControlStep EXMemoryRetainedOwnerStable EXMemoryRetainedOrigin PipelineEmptyWBTokenNoFlush DUTLSUWaitingReportHold.
Module EXMemoryNormalPendingOwnerMinimalWait.
Theorem owner_context q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)e id:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 entry=Some e ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=None ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 /\
 Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Initialize Along History NoTrap Entry Captured Slot WB.
 have Valid:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.actual_validity q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output phase previous edge_inputs view History.
 have[Flush Rest]:=PipelineEmptyWBTokenNoFlush.PipelineEmptyWBTokenNoFlush.no_wb_token_no_flush view tokens Valid WB.
 have Live:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.slot_live view tokens id Valid Slot.
 have PF:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.page_fault_clear view Live Flush NoTrap.
 have Witness:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_witness _ _ _ _ _ _ _ _ _ _ _ _ _ History e Entry.
 have Reached:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History e Entry.
 have[FU[Input[Read[Write Other]]]]:=EXMemoryRetainedOwnerStable.EXMemoryRetainedOwnerStable.owner_preserves_alignment q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs view e id Initialize Along History Witness Reached Captured Slot Flush.
 exact(conj Flush(conj PF(conj FU(conj Read Write)))).
Qed.
Theorem no_backend_holds q choices inputs initial sample samples future k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states) e id mode:
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some states ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 entry=Some e ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=None ->
 List.In mode[::1;2] ->Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 mode ->
 Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry=Some e /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=Some id /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=None.
Proof.
 move=> Whole Initialize Along Run History NoTrap Reset Entry Captured Slot WB Mode Word Backend.
 have[Flush[PF Other]]:=owner_context q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs view e id Initialize Along History NoTrap Entry Captured Slot WB.
 have[_[Metadata[NextEX NextWB]]]:=EXMemoryPendingWaitControlStep.EXMemoryPendingWaitControlStep.owned_wait_no_response q choices inputs initial sample samples future k states tokens stores entry labels cache query output phase previous edge_inputs view e id mode Whole Initialize Along Run History Entry Captured Slot WB Mode Word PF Backend.
 rewrite Reset in Metadata,NextEX. exact(conj Metadata(conj NextEX NextWB)).
Qed.
Theorem partial_holds q choices inputs initial sample samples future k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states) e id:
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some states ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 entry=Some e ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=None ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry=Some e /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=Some id /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=None.
Proof.
 move=> Whole Initialize Along Run History NoTrap RawReset Reset Entry Captured Slot WB Word Partial.
 have[Flush[PF[FU[Read Write]]]]:=owner_context q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs view e id Initialize Along History NoTrap Entry Captured Slot WB.
 have InnerPF:=DUTLSURequestProperties.DUTLSURequestProperties.page_fault_zero view PF.
 have Inner:=DUTLSExecPartialCompletion.DUTLSExecPartialCompletion.partial_response_stalls view Word Partial InnerPF Read Write.
 have[NextEX NextWB]:=EXMemoryNormalPendingOwnerMinimalCompletion.EXMemoryNormalPendingOwnerMinimalCompletion.incomplete_keeps_owner q choices inputs initial sample samples future k states tokens stores entry labels cache query output phase previous edge_inputs view id Whole Initialize Along Run History RawReset Reset Slot FU Flush PF Read Write Inner.
 have Busy:is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { rewrite Word. reflexivity. }
 have Metadata:=DUTLSUWaitingReportHold.DUTLSUWaitingReportHold.waiting_capture_hold view k tokens entry Busy.
 rewrite RawReset in Metadata. rewrite Metadata. exact(conj Entry(conj NextEX NextWB)).
Qed.
Print Assumptions owner_context.
Print Assumptions no_backend_holds.
Print Assumptions partial_holds.
End EXMemoryNormalPendingOwnerMinimalWait.
