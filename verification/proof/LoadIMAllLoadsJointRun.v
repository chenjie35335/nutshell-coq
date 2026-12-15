From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require LoadNarrowJointStep LoadConsumedReceiptOwner LoadSynchronizedNarrowEffects ReferenceNarrowLoadOperandSum LoadLDAllCAddiwJointStep LoadSynchronizedReceiptRun RFPhaseIdlePreservation.
Module LoadIMAllLoadsJointRun.






























Definition store {choices}(point:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.







(* Conditions quantify only consecutive views on this strict original run.
   No RF relation or final data/control equality appears in the boundary. *)
Definition run_support choices inputs initial:Prop:=
 forall current records next_inputs next_states
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs next_states),
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs false=Some next_states ->
 NutProof.RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(store current)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) \/
 ((is_zero(Store.acc 28347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false /\
 exists captured value tail,records=(Some captured,value)::tail /\
 NutProof.LoadLDLiveReceiptOwner.LoadLDLiveReceiptOwner.pending_completed_receipt choices inputs initial current captured /\
 (forall owner,NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->NutProof.LoadLDConditionalNormalCompletion.LoadLDConditionalNormalCompletion.head_overlap_trap_clear choices inputs initial current captured owner)) \/
 (exists kind,is_zero(Store.acc(NutProof.ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.guard kind)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false /\
 exists captured value tail,records=(Some captured,value)::tail /\
 NutProof.LoadConsumedReceiptOwner.LoadConsumedReceiptOwner.pending_consumed_receipt choices inputs initial current captured /\
 NutProof.LoadSynchronizedNarrowEffects.LoadSynchronizedNarrowEffects.observation_control choices inputs initial current captured)).

Theorem execution_relation choices inputs initial:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->run_support choices inputs initial ->
 forall current records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 exists events,ledger_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events /\
 (is_zero(Store.acc 1297%num(store current))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))).
Proof.
 move=>Initialize Along Support current records Execution.
 induction Execution as[reset_inputs inputs0 states view Init Evaluate Prefix Trace|before next records Past IH Link Evaluate].
 - exists[::]. split.
   + exact(ledger_first choices reset_inputs initial 0 inputs0 states view Init Evaluate).
   + move=>Reset. exact(NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.first_evaluation_relation choices reset_inputs initial 0 inputs0 states view Init Evaluate).
 - destruct IH as[events[Ledger Previous]].
   have Allowed:=Support before records(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices next)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices next).
   destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores]in Ledger,Previous,Evaluate|-*.
   pose NextLedger:=ledger_next choices k older i0 s0 i1 s1 tokens stores events v0 v1 Ledger Evaluate.
   eexists. split;first exact NextLedger.
   move=>Reset.
   have Event:=Allowed v1 Past Evaluate.
   case Slot:(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens))=>[checker|].
   + destruct Event as[OldEvent|[LDEvent|NarrowEvent]].
     * exact(NutProof.RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.active_handler choices k older i0 s0 i1 s1 tokens stores events v0 v1 checker Ledger Evaluate Slot Reset OldEvent Previous).
     * destruct LDEvent as [Selected [captured [value [tail [Records [Boundary Trap]]]]]].
       have HeadExecution:NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
        (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of v0 tokens stores entry labels cache query output)((Some captured,value)::tail).
       { rewrite -Records. exact Past. }
       apply(NutProof.LoadLDAllCAddiwJointStep.LoadLDAllCAddiwJointStep.active_joint_step choices inputs initial
        (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of v0 tokens stores entry labels cache query output)captured value tail i1 s1 v1 events checker
        Initialize Along Ledger Evaluate Slot Reset(or_intror Selected)Previous).
       move=>_. exact(conj HeadExecution(conj Boundary Trap)).
     * destruct NarrowEvent as [kind [Selected [captured [value [tail [Records [Boundary Control]]]]]]].
       have HeadExecution:NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
        (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of v0 tokens stores entry labels cache query output)((Some captured,value)::tail).
       { rewrite -Records. exact Past. }
       exact(NutProof.LoadNarrowJointStep.LoadNarrowJointStep.actual_joint_step kind choices inputs initial(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of v0 tokens stores entry labels cache query output)
        captured value tail i1 s1 v1 events Initialize Along HeadExecution Ledger Evaluate Selected Previous Boundary Control Reset).
   + exact(RFPhaseIdlePreservation.RFPhaseIdlePreservation.idle_step choices k older i0 s0 i1 s1 tokens stores events v0 v1 Ledger Evaluate Slot Reset Previous).
Qed.
End LoadIMAllLoadsJointRun.
