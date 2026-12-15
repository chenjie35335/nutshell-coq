From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMActualKnownLinkStep RFPhaseIdlePreservation.
Module IMActualKnownRFProgress.













Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* A remaining obligation is recorded positively at its actual reached point.
   It is not excluded by an environment predicate. Current pending tags are
   precisely PC3 and load7; arithmetic/system cases are implemented. *)
Inductive pending_prefix choices initial whole:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->Prop:=
| pending_here:forall point records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole point records ->NutProof.IMActualKnownLinkStep.IMActualKnownLinkStep.pending_at point ->pending_prefix choices initial whole point
| pending_later:forall before after,pending_prefix choices initial whole before ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->pending_prefix choices initial whole after.
Definition div_admissible choices inputs initial:Prop:=forall point records,
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)point records ->NutProof.IMKnownDispatchPolicy.IMKnownDispatchPolicy.div_boundary(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point)).
Lemma advance_ledger choices initial whole before after events:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 ledger_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)events ->
 exists next_events,ledger_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices after)next_events.
Proof.
 move=>Link Evaluate Ledger.
 destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
 cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in Ledger,Evaluate|-*.
 eexists. exact(ledger_next choices k older i0 s0 i1 s1 tokens stores events v0 v1 Ledger Evaluate).
Qed.
Lemma idle_actual_step choices initial whole before after events:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 ledger_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)events ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=None ->is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
Proof.
 move=>Link Evaluate Ledger Previous Slot Reset.
 destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
 cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in Ledger,Previous,Evaluate,Slot,Reset|-*.
 exact(RFPhaseIdlePreservation.RFPhaseIdlePreservation.idle_step choices k older i0 s0 i1 s1 tokens stores events v0 v1 Ledger Evaluate Slot Reset Previous).
Qed.
(* This actual-next induction has NO abstract handler/closure premise.
   It proves RF whenever all encountered handlers have been implemented and
   otherwise retains an actual PC/load proof-obligation witness. It is not
   yet the final all-IM original assertion endpoint. *)
Theorem execution_relation choices inputs initial:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->div_admissible choices inputs initial ->
 forall current records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 exists events,ledger_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events /\
 ((is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))) \/pending_prefix choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current).
Proof.
 move=>Initialize Domain DivBoundary current records Execution.
 induction Execution as[reset_inputs inputs0 states view Init Evaluate Prefix Trace|before after records Past IH Link Evaluate].
 - exists[::]. split.
   + exact(ledger_first choices reset_inputs initial 0 inputs0 states view Init Evaluate).
   + left. move=>Reset. exact(NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.first_evaluation_relation choices reset_inputs initial 0 inputs0 states view Init Evaluate).
 - destruct IH as[events[Ledger Progress]].
   have[next_events NextLedger]:=advance_ledger choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after events Link Evaluate Ledger.
   exists next_events. split;first exact NextLedger.
   destruct Progress as[Previous|Gap].
   + have Current:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Evaluate.
     case Reset:(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))).
     * case Slot:(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after))=>[owner|].
       -- have Result:=NutProof.IMActualKnownLinkStep.IMActualKnownLinkStep.actual_step choices inputs initial before after records events owner Initialize Domain Past Link Evaluate Ledger Previous Slot Reset(DivBoundary _ _ Current).
          destruct Result as[Related|Pending].
          ++ left. move=>_. exact Related.
          ++ right. exact(pending_here choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after _ Current Pending).
       -- left. move=>_. exact(idle_actual_step choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after events Link Evaluate Ledger Previous Slot Reset).
     * left. move=>Clear. discriminate Clear.
   + right. exact(pending_later choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Gap Link).
Qed.
End IMActualKnownRFProgress.
