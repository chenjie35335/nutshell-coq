From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMActualAllLoadsLinkStep RFPhaseIdlePreservation.
Module IMActualAllLoadsRFProgress.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module K:=IMKnownDispatchPolicy.IMKnownDispatchPolicy.
Module Step:=IMActualAllLoadsLinkStep.IMActualAllLoadsLinkStep.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* A remaining obligation is recorded positively at its actual reached point.
   It is not excluded by an environment predicate. Current pending tags are
   precisely PC3; arithmetic/system cases are implemented. *)
Inductive pending_prefix choices initial whole:P.point choices->Prop:=
| pending_here:forall point records,S.execution choices initial whole point records ->Step.pending_at point ->pending_prefix choices initial whole point
| pending_later:forall before after,pending_prefix choices initial whole before ->P.link Q.LoadQueue choices initial whole before after ->pending_prefix choices initial whole after.
Definition div_admissible choices inputs initial:Prop:=forall point records,
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)point records ->K.div_boundary(A.lane_store(P.actual choices point)).
Lemma advance_ledger choices initial whole before after events:
 P.link Q.LoadQueue choices initial whole before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 ledger_history choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)(P.stores choices before)events ->
 exists next_events,ledger_history choices(P.cycle choices after)(P.states choices after)(P.tokens choices after)(P.stores choices after)next_events.
Proof.
 move=>Link Evaluate Ledger.
 destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
 cbn[P.point_of P.cycle P.states P.tokens P.stores P.inputs P.actual]in Ledger,Evaluate|-*.
 eexists. exact(ledger_next choices k older i0 s0 i1 s1 tokens stores events v0 v1 Ledger Evaluate).
Qed.
Lemma idle_actual_step choices initial whole before after events:
 P.link Q.LoadQueue choices initial whole before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 ledger_history choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)(P.stores choices before)events ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->RF.state_relation(V.view_state(P.actual choices before))) ->
 T.checker_token(P.tokens choices after)=None ->is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->RF.state_relation(V.view_state(P.actual choices after)).
Proof.
 move=>Link Evaluate Ledger Previous Slot Reset.
 destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
 cbn[P.point_of P.cycle P.states P.tokens P.stores P.inputs P.actual]in Ledger,Previous,Evaluate,Slot,Reset|-*.
 exact(RFPhaseIdlePreservation.RFPhaseIdlePreservation.idle_step choices k older i0 s0 i1 s1 tokens stores events v0 v1 Ledger Evaluate Slot Reset Previous).
Qed.
(* This actual-next induction has NO abstract handler/closure premise.
   It proves RF whenever all encountered handlers have been implemented and
   otherwise retains an actual PC proof-obligation witness. It is not
   yet the final all-IM original assertion endpoint. *)
Theorem execution_relation choices inputs initial:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->div_admissible choices inputs initial ->
 forall current records,S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 exists events,ledger_history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)events /\
 ((is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))=true ->RF.state_relation(V.view_state(P.actual choices current))) \/pending_prefix choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current).
Proof.
 move=>Initialize Along Domain DivBoundary current records Execution.
 induction Execution as[reset_inputs inputs0 states view Init Evaluate Prefix Trace|before after records Past IH Link Evaluate].
 - exists[::]. split.
   + exact(ledger_first choices reset_inputs initial 0 inputs0 states view Init Evaluate).
   + left. move=>Reset. exact(RF.first_evaluation_relation choices reset_inputs initial 0 inputs0 states view Init Evaluate).
 - destruct IH as[events[Ledger Progress]].
   have[next_events NextLedger]:=advance_ledger choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after events Link Evaluate Ledger.
   exists next_events. split;first exact NextLedger.
   destruct Progress as[Previous|Gap].
   + have Current:=S.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Evaluate.
     case Reset:(is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))).
     * case Slot:(T.checker_token(P.tokens choices after))=>[owner|].
       -- have Result:=Step.actual_step choices inputs initial before after records events owner Initialize Along Domain Past Link Evaluate Ledger Previous Slot Reset(DivBoundary _ _ Current).
          destruct Result as[Related|Pending].
          ++ left. move=>_. exact Related.
          ++ right. exact(pending_here choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after _ Current Pending).
       -- left. move=>_. exact(idle_actual_step choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after events Link Evaluate Ledger Previous Slot Reset).
     * left. move=>Clear. discriminate Clear.
   + right. exact(pending_later choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Gap Link).
Qed.
Print Assumptions execution_relation.
End IMActualAllLoadsRFProgress.
