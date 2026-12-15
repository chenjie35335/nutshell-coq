From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FrontendOwnerLiveSources IssuePacketPCOwnerChain IssuePredictionOwnerGhost.
Module FrontendOwnerEXFields.

   

Theorem actual_fields choices initial whole current entry last origins items sources owners owner:
 NutProof.FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 exists id capture,owners owner=Some(id,capture) /\ DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id capture /\
 Store.acc 7676%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num capture) /\
 Store.acc 7674%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51298%num capture).
Proof.
 move=>Flow Slot.
 have[issue[id[capture[At[Source[Event[PC[PNPC Branch]]]]]]]]:=FrontendOwnerLiveSources.FrontendOwnerLiveSources.live_source _ _ _ _ _ _ _ _ _ _ owner Flow(or_introl Slot).
 have History:=FrontendOwnerLiveSources.FrontendOwnerLiveSources.history _ _ _ _ _ _ _ _ _ _ Flow.
 have EXPC:=IssuePacketPCOwnerChain.IssuePacketPCOwnerChain.same_owner_ex_pc _ _ _ _ _ _ _(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)owner issue History Slot At.
 have EXPNPC:=IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.same_owner_ex _ _ _ _ _ _ _ owner issue(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)History Slot At.
 unfold IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.predicted in EXPNPC. rewrite At in EXPNPC. cbn[NutProof.EXFunctionHistory.EXFunctionHistory.field_value]in EXPNPC.
 rewrite PC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in EXPC.
 rewrite PNPC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in EXPNPC.
 exists id,capture. exact(conj Source(conj Event(conj EXPC EXPNPC))).
Qed.
Print Assumptions actual_fields.
End FrontendOwnerEXFields.
