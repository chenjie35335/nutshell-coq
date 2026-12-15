From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCWeakJointRFComponent IMActualKnownRFProgress GPRPhaseOriginalResetAssertions IMCPCHeadBankNextStep IMStartupResetExecutionDomain.
Module IMCPCHeadBankExecutionAssembly.















Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Definition initialize choices inputs initial:=
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Definition clear {choices}(point:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point)))=true.







(* Outstanding internal proof infrastructure. This is not a program boundary:
   the actual frontend induction must construct both witnesses from the stated
   execution and authorized domains. It is deliberately outside supported_run. *)
Definition actual_joint_observation_infrastructure choices inputs initial:Prop:=
 initialize choices inputs initial ->lo_assumptions_along choices inputs ->
 NutProof.IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 NutProof.IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 NutProof.IMCWeakJointRFComponent.IMCWeakJointRFComponent.div_admissible choices inputs initial ->NutProof.IMCWeakJointRFComponent.IMCWeakJointRFComponent.observed_canonical choices inputs initial ->
 forall current records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 exists joint:NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.view choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current,
 forall c,List.In c(NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells _ _ _ _ joint) ->
 NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.observed_raw_compatibility choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current c.

Theorem execution_bank choices inputs initial:
 actual_joint_observation_infrastructure choices inputs initial ->
 initialize choices inputs initial ->lo_assumptions_along choices inputs ->
 NutProof.IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 NutProof.IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 NutProof.IMCWeakJointRFComponent.IMCWeakJointRFComponent.div_admissible choices inputs initial ->NutProof.IMCWeakJointRFComponent.IMCWeakJointRFComponent.observed_canonical choices inputs initial ->
 forall current records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 exists events,
 ledger_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events /\
 (clear current ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))).
Proof.
 move=>Infrastructure Init Along Domain ResetDomain Div Formats current records History.
 induction History as[reset_inputs inputs0 states view First Eval PrefixRun Trace|before after records Past IH Link Eval].
 - exists[::]. split.
   + exact(ledger_first choices reset_inputs initial 0 inputs0 states view First Eval).
   + exact(proj1(NutProof.IMCWeakJointRFComponent.IMCWeakJointRFComponent.initialize choices reset_inputs initial 0 inputs0 states view First Eval)).
 - destruct IH as[events[Ledger Bank]].
   have[joint Compatible]:=Infrastructure Init Along Domain ResetDomain Div Formats before records Past.
   have[next_events[NextLedger[NextBank Originals]]]:=
    NutProof.IMCPCHeadBankNextStep.IMCPCHeadBankNextStep.actual_next_ledger_and_original_bank choices inputs initial before after records events joint
     Init Along Domain Past Link Eval Ledger Bank Compatible Div Formats.
   exists next_events. exact(conj NextLedger NextBank).
Qed.

Theorem original_at_point choices inputs initial current records:
 actual_joint_observation_infrastructure choices inputs initial ->
 initialize choices inputs initial ->lo_assumptions_along choices inputs ->
 NutProof.IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 NutProof.IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 NutProof.IMCWeakJointRFComponent.IMCWeakJointRFComponent.div_admissible choices inputs initial ->NutProof.IMCWeakJointRFComponent.IMCWeakJointRFComponent.observed_canonical choices inputs initial ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 List.Forall(fun row=>NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.original_assert(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number row)choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current))NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows.
Proof.
 move=>Infrastructure Init Along Domain ResetDomain Div Formats History.
 have[events[Ledger Bank]]:=execution_bank choices inputs initial Infrastructure Init Along Domain ResetDomain Div Formats current records History.
 exact(GPRPhaseOriginalResetAssertions.GPRPhaseOriginalResetAssertions.all_from_reset_phase(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Bank).
Qed.
End IMCPCHeadBankExecutionAssembly.
