From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXMemoryReportExecutionAncestor EXMemoryReportExecutionAncestorFacts IMCNoExceptionActualPoint IMCNoExceptionExecutionDomain IMCPCExecutionCoupledState IMCPCExecutionNormalNetStep IMCPCJointInvariantDraft IMCPCJointSchema IMCPCNetBankNextStep IMCPCNormalFrontierInitialization IMCPCNormalFrontierResetRelease IMCPCNormalSuccessorFrontier IMCPCObservedNormalNetHead IMCPCObservedNormalNetSuccessorBoundary IMCPCSchemaHeadView IMStartupResetExecutionDomain IMStrictCheckerOwnerWindow IMCWeakJointRFComponent LoRunPrefixSamples LoadSynchronizedReceiptExecution PipelineResetCoherence RFPhaseCorrespondence ReferenceRFActiveEffect.

Module IMCPCNormalNetJointExecution.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Definition clear {choices}(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true.
Definition hot {choices}(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false.
Lemma hot_unobserved choices initial whole current owner:
 hot current ->~IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial whole current owner.
Proof.
 move=>Hot[after[records[Run[Link[Checker AfterCore]]]]].
 have[_ Same]:=@PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current).
 rewrite(IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.checker_tokens _ _ _ _ _ Link)Same Hot in Checker. discriminate Checker.
Qed.
Theorem observed_head_good choices inputs initial current
 (state:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->IMCPCObservedNormalNetSuccessorBoundary.IMCPCObservedNormalNetSuccessorBoundary.observed_first_successor_raw choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 (clear current ->IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.carries choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current state) ->
 forall child tail owner,IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state)=child::tail ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner child=Some owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc child=low 39(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state)).
Proof.
 move=>Init Domain Boundary Carries child tail owner Shape Owner Observed.
 case Core:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))).
 - exact(IMCPCObservedNormalNetHead.IMCPCObservedNormalNetHead.actual_head choices inputs initial current state child tail owner Init Domain Boundary(Carries Core)Shape Owner Observed).
 - exact(False_ind _ (hot_unobserved _ _ _ _ _ Core Observed)).
Qed.
Theorem actual_execution choices inputs initial:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 IMCWeakJointRFComponent.IMCWeakJointRFComponent.div_admissible choices inputs initial ->IMCWeakJointRFComponent.IMCWeakJointRFComponent.observed_canonical choices inputs initial ->
 IMCPCObservedNormalNetSuccessorBoundary.IMCPCObservedNormalNetSuccessorBoundary.observed_first_successor_raw choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 exists state:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current,
 exists events,ledger_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events /\
 (clear current ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))) /\
 (clear current ->IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.carries choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current state) /\
 (hot current ->IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state)=None).
Proof.
 move=>Init Along Domain ResetDomain DivBoundary Formats NetBoundary current records History.
 induction History as[reset_inputs inputs0 states view First Eval0 PrefixRun Trace|before after records Past IH Link Evaluate].
 - pose Run0:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)reset_inputs inputs0 states view First Eval0 PrefixRun Trace.
   pose state:=IMCPCNormalFrontierInitialization.IMCPCNormalFrontierInitialization.state choices reset_inputs initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)inputs0 states view First Eval0 Run0.
   exists state,[::]. split.
   + exact(ledger_first choices reset_inputs initial 0 inputs0 states view First Eval0).
   + split;first exact(proj1(IMCWeakJointRFComponent.IMCWeakJointRFComponent.initialize choices reset_inputs initial 0 inputs0 states view First Eval0)).
     split;first exact(IMCPCNormalFrontierInitialization.IMCPCNormalFrontierInitialization.actual_guarded choices reset_inputs initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)inputs0 states view First Eval0 Run0).
     move=>_. exact(IMCPCNormalFrontierInitialization.IMCPCNormalFrontierInitialization.last_none choices reset_inputs initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)inputs0 states view First Eval0 Run0).
 - have[state[events[Ledger[Bank[Carries LastNone]]]]]:=IH.
   have Good:=observed_head_good choices inputs initial before state Init Domain NetBoundary Carries.
   have[next_events[NextLedger[NextBank Originals]]]:=IMCPCNetBankNextStep.IMCPCNetBankNextStep.actual_next_ledger_and_original_bank choices inputs initial before after records events(IMCPCSchemaHeadView.IMCPCSchemaHeadView.view_of _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state))Init Along Domain Past Link Evaluate Ledger Bank Good DivBoundary Formats.
   have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Evaluate.
   have Positive:0<EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after.
   { rewrite(EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Link). exact(ltn0Sn _). }
   have AfterCore:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear _ _ _ _ _ ResetDomain Future Positive.
   case Core:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))).
   + have Top:is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
     { have Reached:=IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reached _ _ _ _ _ Past.
       rewrite(IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.reached_input _ _ _ _ _ ResetDomain Reached).
       have Word:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_core_word _ _ _ _ _ ResetDomain Past.
       by move:Core;rewrite Word. }
     have[next NextCarries]:=IMCPCExecutionNormalNetStep.IMCPCExecutionNormalNetStep.actual_step choices inputs initial before after records state Init Domain Past Link Evaluate Core AfterCore Top NetBoundary(Carries Core)Bank.
     exists next,next_events. split;first exact NextLedger. split;first exact NextBank. split;first exact(fun _=>NextCarries).
     move=>Hot. by rewrite/hot AfterCore in Hot.
   + have[next NextCarries]:=IMCPCNormalFrontierResetRelease.IMCPCNormalFrontierResetRelease.actual_release choices(head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records state Init(IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.imc_domain _ _ _ Domain)Past Link Evaluate Core(LastNone Core).
     exists next,next_events. split;first exact NextLedger. split;first exact NextBank. split;first exact(fun _=>NextCarries).
     move=>Hot. by rewrite/hot AfterCore in Hot.
Qed.
End IMCPCNormalNetJointExecution.
