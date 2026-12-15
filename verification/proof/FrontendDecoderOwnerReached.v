From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendDecoderOwnerLedger DUTFrontendPipelineExecution EXMemoryReportExecutionAncestorFacts EXMemoryRequestPipelineTrace.
Module FrontendDecoderOwnerReached.










Lemma link_source choices initial whole before after:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)).
Proof.
 move=>Link. have Actual:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_left_execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after Link.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices before)Actual.
 exact(EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices before)Trace(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
Qed.
(* All three source tables follow the same real links. No final-state
   equality or independent capture-event witness joins their histories. *)
Theorem flow_sources choices initial whole current entry last origins items sources owners:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.sources_reached choices initial whole entry /\
 (forall enqueue,DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.sources_reached choices initial whole(sources enqueue)) /\
 (forall owner,DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.sources_reached choices initial whole(owners owner)).
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources owners Past IH Link Eval].
 - repeat split;unfold DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.sources_reached;intros;discriminate.
 - have[Entry[Sources Owners]]:=IH.
   split.
   + exact(DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.advance_reached choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry Entry(link_source choices initial whole before after Link)).
   + split.
     * move=>enqueue id capture At. unfold FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.record in At.
       case Equal:(Nat.eqb enqueue(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))in At.
       -- exact(Entry id capture At).
       -- exact(Sources enqueue id capture At).
     * move=>owner id capture At. unfold FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.record in At.
       case Active:(is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in At.
       -- exact(Owners owner id capture At).
       -- case Equal:(Nat.eqb owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))in At.
          ++ unfold FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.selected in At.
             destruct(origins(to_nat(Store.acc 312%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))))as[|enqueue second packet]eqn:Packet;first discriminate At.
             exact(Sources enqueue id capture At).
          ++ exact(Owners owner id capture At).
Qed.
Theorem owner_source_reached choices initial whole current entry last origins items sources owners:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 forall owner id capture,owners owner=Some(id,capture) ->DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id capture.
Proof.
 move=>Flow. have[_[_ Owners]]:=flow_sources choices initial whole current entry last origins items sources owners Flow.
 exact Owners.
Qed.
Print Assumptions flow_sources.
Print Assumptions owner_source_reached.
End FrontendDecoderOwnerReached.
