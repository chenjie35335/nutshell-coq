From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExecutionNormalNetStep IMPCNormalFrontierInitialization IMPCNormalFrontierResetRelease IMPCNetBankNextStep IMPCObservedNormalNetHead IMStartupResetExecutionDomain IMPCHeadBankExecutionAssembly.
Module IMPCNormalNetJointExecution.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module K:=IMPCJointSchema.IMPCJointSchema.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module Eval:=LoFormalCircuit.LoFormalCircuit.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module Startup:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.
Module Net:=IMPCObservedNormalNetSuccessorBoundary.IMPCObservedNormalNetSuccessorBoundary.
Module SF:=IMPCNormalSuccessorFrontier.IMPCNormalSuccessorFrontier.
Module FI:=IMPCNormalFrontierInitialization.IMPCNormalFrontierInitialization.
Module Component:=IMWeakJointRFComponent.IMWeakJointRFComponent.
Module Div:=IMObservedDIVCommitBoundary.IMObservedDIVCommitBoundary.
Module Format:=PC45ObservedFormatBoundary.PC45ObservedFormatBoundary.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Definition clear {choices}(current:P.point choices):=is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))=true.
Definition hot {choices}(current:P.point choices):=is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))=false.
Lemma hot_unobserved choices initial whole current owner:
 hot current ->~J.wb_observed choices initial whole current owner.
Proof.
 move=>Hot[after[records[Run[Link[Checker AfterCore]]]]].
 have[_ Same]:=@PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(F.Cycle(P.cycle choices current))(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.actual choices current).
 rewrite(IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.checker_tokens _ _ _ _ _ Link)Same Hot in Checker. discriminate Checker.
Qed.
Theorem observed_head_good choices inputs initial current
 (state:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial(Prefix.samples inputs)current):
 Eval.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->Net.observed_first_successor_raw choices initial(Prefix.samples inputs) ->
 (clear current ->SF.carries choices initial(Prefix.samples inputs)current state) ->
 forall child tail owner,K.cells _ _ _ _ _(IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ state)=child::tail ->J.cell_owner child=Some owner ->J.wb_observed choices initial(Prefix.samples inputs)current owner ->J.cell_pc child=low 39(K.expected _ _ _ _ _(IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ state)).
Proof.
 move=>Init Domain Boundary Carries child tail owner Shape Owner Observed.
 case Core:(is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))).
 - exact(IMPCObservedNormalNetHead.IMPCObservedNormalNetHead.actual_head choices inputs initial current state child tail owner Init Domain Boundary(Carries Core)Shape Owner Observed).
 - exact(False_ind _ (hot_unobserved _ _ _ _ _ Core Observed)).
Qed.
Theorem actual_execution choices inputs initial:
 Eval.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(Prefix.samples inputs) ->Startup.domain choices initial(Prefix.samples inputs) ->
 Div.observed_boundary choices inputs initial ->Format.observed_format choices inputs initial ->
 Net.observed_first_successor_raw choices initial(Prefix.samples inputs) ->
 forall current records,S.execution choices initial(Prefix.samples inputs)current records ->
 exists state:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial(Prefix.samples inputs)current,
 exists events,ledger_history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)events /\
 (clear current ->RF.state_relation(V.view_state(P.actual choices current))) /\
 (clear current ->SF.carries choices initial(Prefix.samples inputs)current state) /\
 (hot current ->K.last_retired _ _ _ _ _(IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ state)=None).
Proof.
 move=>Init Along Domain ResetDomain DivBoundary Formats NetBoundary current records History.
 induction History as[reset_inputs inputs0 states view First Eval0 PrefixRun Trace|before after records Past IH Link Evaluate].
 - pose Run0:=S.first choices initial(Prefix.samples inputs)reset_inputs inputs0 states view First Eval0 PrefixRun Trace.
   pose state:=FI.state choices reset_inputs initial(Prefix.samples inputs)inputs0 states view First Eval0 Run0.
   exists state,[::]. split.
   + exact(ledger_first choices reset_inputs initial 0 inputs0 states view First Eval0).
   + split;first exact(proj1(Component.initialize choices reset_inputs initial 0 inputs0 states view First Eval0)).
     split;first exact(FI.actual_guarded choices reset_inputs initial(Prefix.samples inputs)inputs0 states view First Eval0 Run0).
     move=>_. exact(FI.last_none choices reset_inputs initial(Prefix.samples inputs)inputs0 states view First Eval0 Run0).
 - have[state[events[Ledger[Bank[Carries LastNone]]]]]:=IH.
   have Good:=observed_head_good choices inputs initial before state Init Domain NetBoundary Carries.
   have[next_events[NextLedger[NextBank Originals]]]:=IMPCNetBankNextStep.IMPCNetBankNextStep.actual_next_ledger_and_original_bank choices inputs initial before after records events(IMPCSchemaHeadView.IMPCSchemaHeadView.view_of _ _ _ _ _(IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ state))Init Along Domain Past Link Evaluate Ledger Bank Good DivBoundary Formats.
   have Future:=S.next choices initial(Prefix.samples inputs)before after records Past Link Evaluate.
   have Positive:0<P.cycle choices after.
   { rewrite(EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Link). exact(ltn0Sn _). }
   have AfterCore:=Startup.actual_later_clear _ _ _ _ _ ResetDomain Future Positive.
   case Core:(is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))).
   + have Top:is_zero(Store.acc 2%num(A.lane_store(P.actual choices before)))=true.
     { have Reached:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached _ _ _ _ _ Past.
       rewrite(Startup.reached_input _ _ _ _ _ ResetDomain Reached).
       have Word:=Startup.actual_core_word _ _ _ _ _ ResetDomain Past.
       by move:Core;rewrite Word. }
     have[next NextCarries]:=IMPCExecutionNormalNetStep.IMPCExecutionNormalNetStep.actual_step choices inputs initial before after records state Init Domain Past Link Evaluate Core AfterCore Top NetBoundary(Carries Core)Bank.
     exists next,next_events. split;first exact NextLedger. split;first exact NextBank. split;first exact(fun _=>NextCarries).
     move=>Hot. by rewrite/hot AfterCore in Hot.
   + have[next NextCarries]:=IMPCNormalFrontierResetRelease.IMPCNormalFrontierResetRelease.actual_release choices(head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))initial(Prefix.samples inputs)before after records state Init(D.im_domain _ _ _ Domain)Past Link Evaluate Core(LastNone Core).
     exists next,next_events. split;first exact NextLedger. split;first exact NextBank. split;first exact(fun _=>NextCarries).
     move=>Hot. by rewrite/hot AfterCore in Hot.
Qed.
Print Assumptions actual_execution.
End IMPCNormalNetJointExecution.
