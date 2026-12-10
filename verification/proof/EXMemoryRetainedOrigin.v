From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryRequestPipelineTrace EXMemoryReportJointExecution EXMemoryRequestPipelineExecution DUTMemoryReachedView DUTLSULegalInputRun DUTLSURequestOwner DUTMemoryLegalRequestOrigin EXTokenHistoryValidity EXFunctionPacketOrigin EXFunctionHistoryRaw EXMemoryReportJointWitness.
Module EXMemoryRetainedOrigin.
Theorem current_capture_reached q choices initial whole k states tokens stores entry labels cache query output :
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 EXMemoryReportJointExecution.EXMemoryReportJointExecution.captures_reached choices initial whole entry.
Proof.
 move=> History. induction History as
 [initial_inputs k inputs states view Initialize Evaluate Reached
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 History IH Evaluate Reached].
 - by move=> e Same;discriminate Same.
 - apply(EXMemoryReportJointExecution.EXMemoryReportJointExecution.advance_reached choices initial whole k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry IH).
   exact(EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)).
Qed.
Theorem current_capture_witness q choices initial whole k states tokens stores entry labels cache query output :
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 forall e,entry=Some e ->EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed choices stores e.
Proof.
 move=> History e At.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Cache:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Queue:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue _ _ _ _ _ _ _ _ _ Cache.
 have Joint:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint _ _ _ _ _ _ _ _ Queue.
 exact(EXMemoryReportJointWitness.EXMemoryReportJointWitness.same_history_capture_witness _ _ _ _ _ _ Joint e At).
Qed.
Print Assumptions current_capture_reached.
Print Assumptions current_capture_witness.
End EXMemoryRetainedOrigin.
