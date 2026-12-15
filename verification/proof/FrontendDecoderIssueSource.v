From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FrontendDecoderPacketSources DUTQueueIssueOrigin DUTQueuePayloadOriginIssue DUTQueuePredictionOriginIssue DUTQueueBranchIndexOriginIssue.
Module FrontendDecoderIssueSource.

    
Theorem actual_issue choices initial whole current entry last origins items sources:
 NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.flow choices initial whole current entry last origins items sources ->
 is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 exists enqueue second store id capture,
 origins(to_nat(Store.acc 312%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))))=NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket enqueue second store /\
 sources enqueue=Some(id,capture) /\
 NutProof.DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id capture /\ id<enqueue /\
 Store.acc 8141%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num capture) /\
 Store.acc 8140%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51298%num capture) /\
 Store.acc 8108%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 51296%num capture).
Proof.
 move=>Flow Active.
 have[_ Decoder]:=NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ Flow.
 have[History _]:=NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow_facts _ _ _ _ _ _ Decoder.
 have[enqueue[second[store[At[Earlier Capture]]]]]:=DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture _ _ _ _ _ origins(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)History Active.
 have Facts:=NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.pointer_facts _ _ _ _ _ _ Decoder.
 have Bound:=DUTQueuePointerFacts.DUTQueuePointerFacts.tail_bound _ Facts.
 have Supported:=NutProof.FrontendDecoderPacketSources.FrontendDecoderPacketSources.actual_sources _ _ _ _ _ _ _ _ _ Flow.
 have[First[id[capture[Source[PC[PNPC Branch]]]]]]:=Supported _ enqueue second store Bound At.
 have[Before Event]:=NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.source_capture _ _ _ _ _ _ _ _ _ Flow enqueue id capture Source.
 have ActualPC:=DUTQueuePayloadOriginIssue.DUTQueuePayloadOriginIssue.history_issue_payload _ _ _ _ _ origins(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)0 History(erefl true).
 have ActualPNPC:=DUTQueuePredictionOriginIssue.DUTQueuePredictionOriginIssue.history_issue_payload _ _ _ _ _ origins(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)0 History(erefl true).
 have ActualBranch:=DUTQueueBranchIndexOriginIssue.DUTQueueBranchIndexOriginIssue.history_issue_payload _ _ _ _ _ origins(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)0 History(erefl true).
 rewrite At in ActualPC. rewrite At in ActualPNPC. rewrite At in ActualBranch.
 subst second. change(Store.acc 8141%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 3387%num store))in ActualPC.
 change(Store.acc 8140%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 3386%num store))in ActualPNPC.
 change(Store.acc 8108%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 3354%num store))in ActualBranch.
 exists enqueue,false,store,id,capture.
 split;first exact At. split;first exact Source. split;first exact Event. split;first exact Before.
 rewrite PC in ActualPC. rewrite PNPC in ActualPNPC. rewrite Branch in ActualBranch.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in ActualPC.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in ActualPNPC.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in ActualBranch.
 exact(conj ActualPC(conj ActualPNPC ActualBranch)).
Qed.
Print Assumptions actual_issue.
End FrontendDecoderIssueSource.
