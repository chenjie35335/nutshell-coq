From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadDataReceiptHistory LoadReceiptResponseProvenance EXMemoryReportExecutionAncestorFacts.
Module LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module H:=LoadDataReceiptHistory.LoadDataReceiptHistory.
Module D:=LoadDataQueueContents.LoadDataQueueContents.
Module E:=MemoryQueueHistory.MemoryQueueHistory.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module Trace:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.

(* This stronger execution records the successful edge at each exact EF
   link. Two independently obtained histories are never joined by equality
   of their final states. *)
Inductive execution choices initial whole:P.point choices->seq H.record->Prop:=
| first:forall reset_inputs inputs states
 (view:V.edge_view choices(F.Cycle 0)initial inputs states),
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 R.eval_module choices(F.Cycle 0)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 EF.prefix_execution choices initial whole states ->
 Trace.history Q.LoadQueue choices initial whole 0 states
  EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None ->
 execution choices initial whole
  (P.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)[::]
| next:forall before after records,
 execution choices initial whole before records ->
 P.link Q.LoadQueue choices initial whole before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::]
  (P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 execution choices initial whole after
  (H.advance(E.event_of Q.LoadQueue(V.view_state(P.actual choices after)))
   (P.entry choices after)(D.payload(V.view_state(P.actual choices after)))records).

Theorem actual_execution choices initial whole p records:
 execution choices initial whole p records ->PF.actual_execution Q.LoadQueue choices initial whole p.
Proof.
 move=>History. destruct History as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past Link Eval].
 - exact(EF.execution_first Q.LoadQueue choices initial whole reset_inputs inputs states view Init Prefix Trace0).
 - exact(PF.link_right_execution Q.LoadQueue choices initial whole before after Link).
Qed.

Theorem data_history choices initial whole p records:
 execution choices initial whole p records ->
 H.history choices(P.cycle choices p)(P.states choices p)(P.tokens choices p)(P.stores choices p)(P.entry choices p)records.
Proof.
 move=>History. induction History as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - exact(H.first choices reset_inputs initial 0 inputs states view Init Eval).
 - destruct Link as[k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Execution Prefix Trace1].
   cbn[P.point_of P.cycle P.states P.inputs P.actual P.tokens P.stores P.entry]in IH,Eval|-*.
   exact(H.next choices k older i0 s0 i1 s1 tok origin captured records v0 v1 IH Eval).
Qed.

Theorem erased_labels choices initial whole p records:
 execution choices initial whole p records ->H.erase records= P.labels choices p.
Proof.
 move=>History. induction History as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - reflexivity.
 - rewrite H.erase_advance IH.
   destruct Link. reflexivity.
Qed.

Definition birth choices initial whole (current:P.point choices)(item:H.record):Prop:=
 exists before response steps,
 P.link Q.LoadQueue choices initial whole before response /\
 P.ancestor Q.LoadQueue choices initial whole steps response current /\
 E.normal(E.event_of Q.LoadQueue(V.view_state(P.actual choices response)))=true /\
 E.enqueue(E.event_of Q.LoadQueue(V.view_state(P.actual choices response)))=true /\
 item.1= P.entry choices response /\item.2=D.payload(V.view_state(P.actual choices response)).

Lemma birth_extend choices initial whole before after item:
 P.link Q.LoadQueue choices initial whole before after ->
 birth choices initial whole before item ->birth choices initial whole after item.
Proof.
 move=>Link[previous[response[steps[Born[Path[Normal[Accepted[Label Value]]]]]]]].
 exists previous,response,(Nat.add steps 1). split;first exact Born.
 split.
 - exact(P.compose Q.LoadQueue choices initial whole steps 1 response before after Path
    (P.earlier Q.LoadQueue choices initial whole 0 before after after Link(P.here Q.LoadQueue choices initial whole after))).
 - exact(conj Normal(conj Accepted(conj Label Value))).
Qed.

Theorem numbered_births choices initial whole current records:
 execution choices initial whole current records ->List.Forall(birth choices initial whole current)records.
Proof.
 move=>History. induction History as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - constructor.
 - apply LoadReceiptResponseProvenance.LoadReceiptResponseProvenance.advance_guarded_forall.
   + eapply List.Forall_impl;last exact IH.
     intros item Old. exact(birth_extend choices initial whole before after item Link Old).
   + move=>Normal Accepted. exists before,after,0.
     split;first exact Link. split;first exact(P.here Q.LoadQueue choices initial whole after).
     exact(conj Normal(conj Accepted(conj erefl erefl))).
Qed.

Print Assumptions numbered_births.
End LoadSynchronizedReceiptExecution.
