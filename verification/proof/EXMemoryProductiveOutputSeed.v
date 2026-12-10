From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemorySuccessfulQueryOwnerStep EXMemorySuccessfulOutputFaultClear EXMemoryPendingWaitControlStep EXMemoryPendingBackendQuiet EXMemoryPendingOutputCorrespondence.
Module EXMemoryProductiveOutputSeed.
Definition productive_output (state:LoCircuit.LoCircuit.module_state)(tokens:EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens)(entry:option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture)(output:EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture):Prop:=
 exists e id, entry=Some e /\ EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\ EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_ex_token output=Some id /\ EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id /\ EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=None /\ Store.acc 41561%num(LoCircuit.LoCircuit.current_values state)=[::false].
Theorem successful_transfer_starts_productive_output q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output c d after_inputs after_states
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states after_inputs after_states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 query=Some c ->
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)query output=Some d ->
 productive_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry)d.
Proof.
 move=>Initialize Along E Query Recorded.
 have[e[id[Entry[Token[Captured[EX WB]]]]]]:=EXMemorySuccessfulQueryOwnerStep.EXMemorySuccessfulQueryOwnerStep.successful_query_transfer_keeps_owner q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output c d Initialize Along E Query Recorded.
 have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E.
 have OutputNone:output=None.
 { have Separate:=@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.credits_separate _ _ _ _ _ _ Flow.
   destruct Separate as[Impossible|None];last exact None. rewrite Query in Impossible. discriminate Impossible. }
 have Capture:is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { unfold EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output in Recorded.
   rewrite OutputNone in Recorded.
   case Valid:(is_zero(Store.acc 3554%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))in Recorded;first discriminate Recorded.
   case Capture:(is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Recorded;first discriminate Recorded. exact Capture. }
 have PF:=EXMemorySuccessfulOutputFaultClear.EXMemorySuccessfulOutputFaultClear.actual_successful_output_next_clear q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output after_inputs after_states after Initialize Along E Capture.
 exists e,id. exact(conj Entry(conj Token(conj Captured(conj EX(conj WB PF))))).
Qed.
Print Assumptions successful_transfer_starts_productive_output.
End EXMemoryProductiveOutputSeed.
