From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFWaitingFirstConsumer.
Module IMCFrontendSegmentFacts.



Lemma execution choices initial whole first current:
 NutProof.IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole first current ->exists records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records.
Proof.
 move=>Segment. destruct Segment as[current records Run|first before after records Segment Run Link Eval].
 - by exists records.
 - eexists. exact(NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial whole before after records Run Link Eval).
Qed.
Lemma first_edge_eval choices initial whole first current:
 NutProof.IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole first current ->first=current \/
 exists next records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole first records /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole first next /\
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices next))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices first)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices next)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices next) /\
 NutProof.IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole next current.
Proof.
 move=>Segment. induction Segment as[current records Run|first before after records Segment IH Run Link Eval].
 - by left.
 - right. destruct IH as[Same|[next[oldrecords[Past[Step[StepEval Suffix]]]]]].
   + subst before. exists after,records. split;first exact Run. split;first exact Link. split;first exact Eval.
     exact(NutProof.IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment_here choices initial whole after _(NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial whole first after records Run Link Eval)).
   + exists next,oldrecords. split;first exact Past. split;first exact Step. split;first exact StepEval.
     exact(NutProof.IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.followed choices initial whole next before after records Suffix Run Link Eval).
Qed.
Lemma quiet_trans choices initial whole first middle current:
 NutProof.IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole first middle ->NutProof.IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole middle current ->NutProof.IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole first current.
Proof.
 move=>Prefix Path. induction Path as[current|start before after records Path IH Run Link Eval Reset Flush NoCapture].
 - exact Prefix.
 - exact(NutProof.IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.advance choices initial whole first before after records(IH Prefix)Run Link Eval Reset Flush NoCapture).
Qed.
End IMCFrontendSegmentFacts.
