From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemorySuccessfulOutputFaultClear EXMemoryPendingWaitControlStep EXMemoryPendingBackendQuiet EXMemoryPendingOutputCorrespondence.
Module EXMemorySuccessfulQueryOwnerStep.
Theorem successful_query_transfer_keeps_owner q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output c d:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 query=Some c ->
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)query output=Some d ->
 exists e id,
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry=Some e /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\
 EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_ex_token d=Some id /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=Some id /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=None.
Proof.
 move=>Initialize Along E Query Recorded. have Saved:=Recorded.
 have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have OutputNone:output=None.
 { have Separate:=@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.credits_separate _ _ _ _ _ _ Flow.
   destruct Separate as[Impossible|None];last exact None. rewrite Query in Impossible. discriminate Impossible. }
 have[Capture Same]:is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\ d=c.
 { unfold EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output in Recorded.
   rewrite OutputNone in Recorded.
   case Valid:(is_zero(Store.acc 3554%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))in Recorded;first discriminate Recorded.
   case Capture:(is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Recorded;first discriminate Recorded.
   rewrite Query in Recorded. injection Recorded as Equal. split;first exact Capture. symmetry;exact Equal. }
 have[PF Rest]:=EXMemorySuccessfulOutputFaultClear.EXMemorySuccessfulOutputFaultClear.actual_successful_output_fault_clear q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Capture.
 have Reset:=EXMemoryPendingOutputCorrespondence.EXMemoryPendingOutputCorrespondence.next_output_reset_clear q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs view d History Saved.
 have[id[Captured[Slot WB]]]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.query_owned _ _ _ _ _ _ Flow)c Query.
 have[e[Entry[Token[Cycle Source]]]]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.query_matches _ _ _ _ _ _ Flow)c Query.
 have CapturedE:EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id by rewrite Token Captured.
 have NoCPU:~EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache.
 { move=>Credit. have[_[Empty Other]]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cache_stage _ _ _ _ _ _ Flow)Credit.
   rewrite Query in Empty. discriminate Empty. }
 have Backend:=EXMemoryPendingBackendQuiet.EXMemoryPendingBackendQuiet.no_cpu_credit_backend_false q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs view History NoCPU.
 have[mode[Mode Word]]:exists mode,List.In mode[::1;2] /\ Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 mode.
 { have Stage:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.query_stage _ _ _ _ _ _ Flow)c Query.
   destruct Stage as[One|Two];[exists 1;split;[left;reflexivity|exact One]|exists 2;split;[right;left;reflexivity|exact Two]]. }
 have Prefix:EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.prefix_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)states.
 { destruct E;assumption. }
 destruct Prefix as[sample[samples[future[Whole Run]]]].
 have[_[Metadata[NextEX NextWB]]]:=EXMemoryPendingWaitControlStep.EXMemoryPendingWaitControlStep.owned_wait_no_response q choices inputs initial sample samples future k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs view e id mode Whole Initialize Along Run History Entry CapturedE Slot WB Mode Word PF Backend.
 rewrite Reset in Metadata,NextEX.
 exists e,id. split;first exact Metadata. split;first exact CapturedE.
 split;first by rewrite Same Captured. exact(conj NextEX NextWB).
Qed.
Print Assumptions successful_query_transfer_keeps_owner.
End EXMemorySuccessfulQueryOwnerStep.
