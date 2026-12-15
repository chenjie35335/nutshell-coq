From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMStrictLinkedCheckerWindow IMCPCExpectedCursorQuietStep.
From NutProof Require IMCExceptionSystemSlot IMCExceptionSyncedEvents IMCExceptionMemoryOwner IMCExceptionFaultOwnerHistory
 IMCExceptionReferenceEvent IMCExceptionReferenceWord IMCExceptionTrapPCLink IMCExceptionFaultOwnerPayload.
Module IMCExceptionEventPoint.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.
Import IMCExceptionFaultOwnerBus.IMCExceptionFaultOwnerBus.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module Store.acc TE.vtyp.

Section Actual.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2).
Local Notation s := (lane_store obs).

Lemma actual_commit :
 is_zero(Store.acc 9772%num s)=false -> Store.acc 9772%num s=[::true].
Proof. exact(IMCExceptionSystemSlot.IMCExceptionSystemSlot.actual_commit ex wb obs). Qed.

Theorem active_payload samples initial :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
   1 [::lo_module_0] 0%num [::] [::] (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)
   (LoRunPrefixSamples.LoRunPrefixSamples.samples samples)) true=Some initial ->
 lo_assumptions_along choices samples ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.prefix_execution choices initial
    (LoRunPrefixSamples.LoRunPrefixSamples.samples samples) s1 ->
 IMCExceptionMemoryBranch.IMCExceptionMemoryBranch.classified s ->
 Store.acc 8462%num s=[::true] ->
 is_zero(Store.acc 9772%num s)=false -> is_zero(Store.acc 14810%num s)=false ->
 Store.acc 8601%num s=Store.acc 14718%num s ->
 Store.acc 8454%num s=Store.acc 8906%num s /\ Store.acc 8456%num s=Store.acc 8909%num s.
Proof.
 move=>Init Along [sample [rest [future [Prefix Exec]]]] Class Active Valid Event PC.
 have Commit:=actual_commit Valid.
 have [Capture [_ [_ [_ Raw]]]]:=committed_instruction ex wb obs Commit.
 split.
 - destruct Class as [Off|[op [Selected _]]];first by rewrite Active in Off.
   have Encoding:=IMCExceptionFaultOwnerHistory.IMCExceptionFaultOwnerHistory.committed_encoding
     ex wb obs samples initial sample rest future Prefix Init Along Exec Commit.
   symmetry. apply (IMCExceptionReferenceWord.IMCExceptionReferenceWord.word_agreement obs op Selected Event Raw).
   by rewrite -Raw.
 - rewrite (event_pc_raw ex wb obs) (IMCExceptionFaultOwnerPayload.IMCExceptionFaultOwnerPayload.same_pc ex)
     (IMCExceptionTrapPCLink.IMCExceptionTrapPCLink.captured_payload ex wb obs Capture) PC.
   by rewrite (IMCExceptionReferenceEvent.IMCExceptionReferenceEvent.event_pc obs)
     /ReferenceEventLocalEffects.ReferenceEventLocalEffects.active Valid Event.
Qed.
End Actual.

Theorem linked choices samples initial before after records :
 let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples in
 let s:=lane_store(actual choices after) in
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
   1 [::lo_module_0] 0%num [::] [::] (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole) true=Some initial ->
 lo_assumptions_along choices samples ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (cycle choices after))
  1 [::lo_module_0] 0%num [::] (states choices before) (inputs choices after) false=Some (states choices after) ->
 IMCExceptionMemoryBranch.IMCExceptionMemoryBranch.classified s ->
 Store.acc 8462%num s=[::true] ->
 is_zero(Store.acc 9772%num s)=false -> is_zero(Store.acc 14810%num s)=false ->
 Store.acc 8601%num s=Store.acc 14718%num s ->
 Store.acc 8454%num s=Store.acc 8906%num s /\ Store.acc 8456%num s=Store.acc 8909%num s.
Proof.
 move=>whole s Init Along Run Link Eval Class Active Valid Event PC.
 have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run Link Eval.
 have [owner Slot]:exists owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (tokens choices after)=Some owner.
 { case Token:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (tokens choices after))=>[owner|];first by exists owner.
   have Empty:=IMCPCExpectedCursorQuietStep.IMCPCExpectedCursorQuietStep.checker_empty_valid_zero
     choices initial whole after _ Future Token.
   by rewrite /s Empty in Valid. }
 have [ex [previous_records [Past [First _]]]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.previous_ex
   choices initial whole before after records owner Run Link Slot.
 have WB:EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.prefix_execution choices initial whole (states choices before).
 { destruct First as [k older i0 s0 i1 s1 tok org cap queued credit pending buffered v0 v1 Actual Prefix History]. exact Prefix. }
 have [middle [obs [M O]]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.two_views
   _ _ _ _ _ _ First Link.
 have Compare:=active_payload (actual choices ex) middle obs samples initial Init Along WB.
 rewrite O in Compare. exact(Compare Class Active Valid Event PC).
Qed.
End IMCExceptionEventPoint.
