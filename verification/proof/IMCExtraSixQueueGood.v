From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require LoadSynchronizedReceiptExecution FetchQueueOriginStep FetchQueueOriginState.
Module IMCExtraSixQueueGood.
Theorem actual_good choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists source,FetchQueueOriginState.FetchQueueOriginState.good(fun _=>True)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)source.
Proof.
 move=>Run. induction Run as[reset_inputs edge_inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - exists FetchQueueOriginState.FetchQueueOriginState.cleared. exact(FetchQueueOriginState.FetchQueueOriginState.initialized(fun _=>True)choices reset_inputs initial Init).
 - have[source Good]:=IH.
   have[head[enq[reset[Bound[Head[Enq[Reset[Input Next]]]]]]]]:=FetchQueueOriginStep.FetchQueueOriginStep.actual_step(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)(fun _=>True)source Good(fun _=>I).
   destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   eexists. exact Next.
Qed.
End IMCExtraSixQueueGood.
