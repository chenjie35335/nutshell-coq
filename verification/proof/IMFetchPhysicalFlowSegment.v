From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchPhysicalTagFlow IBFWaitingFirstConsumer.
Module IMFetchPhysicalFlowSegment.
Module F:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module Tag:=IMFetchResponseRequestTagOrder.IMFetchResponseRequestTagOrder.
Theorem actual_extend choices reset_sample initial whole first current:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->W.segment choices initial whole first current ->
 forall cache0 relay0 q0 seed,F.flow choices initial whole first cache0 relay0 q0 seed ->
 exists cache relay q,F.flow choices initial whole current cache relay q seed /\
 Tag.span choices initial whole first cache0 current cache.
Proof.
 move=>Init Domain Segment. induction Segment as[current records Execution|first before after records Segment IH Execution Link Eval];move=>cache0 relay0 q0 seed Flow.
 - exists cache0,relay0,q0. exact(conj Flow(Tag.same choices initial whole current cache0)).
 - have[cache[relay[q[Past Trace]]]]:=IH cache0 relay0 q0 seed Flow.
   have[Joint _]:=F.facts _ _ _ _ _ _ _ _ Past.
   have[head[enq[reset[Bound[Head[Enq[Reset Next]]]]]]]:=IMFetchNonemptyRequestTagsStep.IMFetchNonemptyRequestTagsStep.actual_step choices reset_sample initial whole before after records cache relay q Init Domain Execution Link Joint.
   eexists; eexists; eexists. split.
   + exact(F.step choices initial whole before after cache relay q seed records head enq reset Past Execution Link Bound Head Enq Reset Next).
   + exact(Tag.step choices initial whole first cache0 before cache after records relay Trace Execution Link).
Qed.
Print Assumptions actual_extend.
End IMFetchPhysicalFlowSegment.
