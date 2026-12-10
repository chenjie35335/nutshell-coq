From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IBFWaitingFirstConsumer LoadSynchronizedReceiptExecution EXMemoryReportExecutionAncestorFacts.
Module IBFWaitingActualSegments.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Theorem actual_segment_at choices initial whole current records:
 S.execution choices initial whole current records ->forall id,Nat.le id(P.cycle choices current) ->
 exists point prior_records,S.execution choices initial whole point prior_records /\
 P.cycle choices point=id /\W.segment choices initial whole point current.
Proof.
 move=>Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past IH Link Eval];move=>id Bound.
 - have Zero:id= 0 by cbn[P.cycle P.point_of]in Bound;lia. subst id.
   exists(P.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None),[::].
   have First:=S.first choices initial whole reset_inputs inputs states view Init Eval Prefix Trace.
   split;first exact First. split;first reflexivity.
   exact(W.segment_here choices initial whole _ _ First).
 - destruct(Nat.eq_dec id(P.cycle choices after))as[Same|Different].
   + eexists after;eexists. have Next:=S.next choices initial whole before after records Past Link Eval.
     split;first exact Next. split;first exact(Logic.eq_sym Same).
     exact(W.segment_here choices initial whole _ _ Next).
   + have Cycle:=PF.link_cycle Q.LoadQueue choices initial whole before after Link.
     have Earlier:Nat.le id(P.cycle choices before)by rewrite Cycle in Bound;lia.
     have[point[prior_records[Previous[At Segment]]]]:=IH id Earlier.
     exists point,prior_records. split;first exact Previous. split;first exact At.
     exact(W.followed choices initial whole point before after records Segment Past Link Eval).
Qed.
Lemma predecessor choices initial whole current records:
 S.execution choices initial whole current records ->Nat.lt 0(P.cycle choices current) ->
 exists previous prior_records,S.execution choices initial whole previous prior_records /\
 P.link Q.LoadQueue choices initial whole previous current /\
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices current))1[::NutCoreModel.lo_module_0]0%num[::](P.states choices previous)(P.inputs choices current)false=Some(P.states choices current).
Proof.
 move=>Execution Positive. destruct Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past Link Eval].
 - cbn[P.cycle P.point_of]in Positive. lia.
 - exists before,records. exact(conj Past(conj Link Eval)).
Qed.
(* The complete two-edge producer window and its future segment are recovered
   from one actual initialized execution. No external prefix membership or
   equality of independently selected histories is required. *)
Theorem actual_producer_window choices initial whole current records id:
 S.execution choices initial whole current records ->Nat.le 2 id ->Nat.le id(P.cycle choices current) ->
 exists before cursor first before_records cursor_records first_records,
 S.execution choices initial whole before before_records /\
 S.execution choices initial whole cursor cursor_records /\
 S.execution choices initial whole first first_records /\P.cycle choices first=id /\
 P.link Q.LoadQueue choices initial whole before cursor /\
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices cursor))1[::NutCoreModel.lo_module_0]0%num[::](P.states choices before)(P.inputs choices cursor)false=Some(P.states choices cursor) /\
 P.link Q.LoadQueue choices initial whole cursor first /\
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices first))1[::NutCoreModel.lo_module_0]0%num[::](P.states choices cursor)(P.inputs choices first)false=Some(P.states choices first) /\
 W.segment choices initial whole first current.
Proof.
 move=>Execution Bound Age.
 have[first[first_records[First[At Segment]]]]:=actual_segment_at choices initial whole current records Execution id Age.
 have Positive:Nat.lt 0(P.cycle choices first)by rewrite At;lia.
 have[cursor[cursor_records[Cursor[Enter EvalFirst]]]]:=predecessor choices initial whole first first_records First Positive.
 have Cycle:=PF.link_cycle Q.LoadQueue choices initial whole cursor first Enter.
 have PositiveCursor:Nat.lt 0(P.cycle choices cursor)by rewrite Cycle in At;lia.
 have[before[before_records[Before[Link EvalCursor]]]]:=predecessor choices initial whole cursor cursor_records Cursor PositiveCursor.
 exists before,cursor,first,before_records,cursor_records,first_records.
 exact(conj Before(conj Cursor(conj First(conj At(conj Link(conj EvalCursor(conj Enter(conj EvalFirst Segment)))))))).
Qed.
Print Assumptions actual_producer_window.
End IBFWaitingActualSegments.
