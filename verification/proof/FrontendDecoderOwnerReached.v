From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendDecoderOwnerLedger DUTFrontendPipelineExecution EXMemoryReportExecutionAncestorFacts EXMemoryRequestPipelineTrace.
Module FrontendDecoderOwnerReached.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module L:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module E:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module T:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Lemma link_source choices initial whole before after:
 P.link Q.LoadQueue choices initial whole before after ->
 E.reached choices initial whole(P.cycle choices before)(A.lane_store(P.actual choices before)).
Proof.
 move=>Link. have Actual:=PF.link_left_execution Q.LoadQueue choices initial whole before after Link.
 have Trace:=EF.projects_trace Q.LoadQueue choices initial whole(P.cycle choices before)(P.previous choices before)(P.inputs choices before)(P.states choices before)(P.actual choices before)(P.tokens choices before)(P.stores choices before)(P.entry choices before)(P.labels choices before)(P.cache choices before)(P.query choices before)(P.output choices before)Actual.
 exact(T.current_reached Q.LoadQueue choices initial whole(P.cycle choices before)(P.states choices before)(P.tokens choices before)(P.stores choices before)(P.entry choices before)(P.labels choices before)(P.cache choices before)(P.query choices before)(P.output choices before)Trace(V.view_state(P.actual choices before))(V.view_root(P.actual choices before))).
Qed.
(* All three source tables follow the same real links. No final-state
   equality or independent capture-event witness joins their histories. *)
Theorem flow_sources choices initial whole current entry last origins items sources owners:
 G.flow choices initial whole current entry last origins items sources owners ->
 E.sources_reached choices initial whole entry /\
 (forall enqueue,E.sources_reached choices initial whole(sources enqueue)) /\
 (forall owner,E.sources_reached choices initial whole(owners owner)).
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources owners Past IH Link Eval].
 - repeat split;unfold E.sources_reached;intros;discriminate.
 - have[Entry[Sources Owners]]:=IH.
   split.
   + exact(E.advance_reached choices initial whole(P.cycle choices before)(A.lane_store(P.actual choices before))entry Entry(link_source choices initial whole before after Link)).
   + split.
     * move=>enqueue id capture At. unfold L.record in At.
       case Equal:(Nat.eqb enqueue(P.cycle choices before))in At.
       -- exact(Entry id capture At).
       -- exact(Sources enqueue id capture At).
     * move=>owner id capture At. unfold G.record in At.
       case Active:(is_zero(Store.acc 8324%num(A.lane_store(P.actual choices before))))in At.
       -- exact(Owners owner id capture At).
       -- case Equal:(Nat.eqb owner(P.cycle choices before))in At.
          ++ unfold G.selected in At.
             destruct(origins(to_nat(Store.acc 312%num(A.lane_store(P.actual choices before)))))as[|enqueue second packet]eqn:Packet;first discriminate At.
             exact(Sources enqueue id capture At).
          ++ exact(Owners owner id capture At).
Qed.
Theorem owner_source_reached choices initial whole current entry last origins items sources owners:
 G.flow choices initial whole current entry last origins items sources owners ->
 forall owner id capture,owners owner=Some(id,capture) ->E.reached choices initial whole id capture.
Proof.
 move=>Flow. have[_[_ Owners]]:=flow_sources choices initial whole current entry last origins items sources owners Flow.
 exact Owners.
Qed.
Print Assumptions flow_sources.
Print Assumptions owner_source_reached.
End FrontendDecoderOwnerReached.
