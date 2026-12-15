From NutProof Require IMCExceptionRouting.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionRFWeakJointRFComponent IMCExceptionObservedHead IMCExceptionOrdinarySuccessor.
From NutProof Require IMActualKnownRFProgress GPRPhaseOriginalResetAssertions IMCPCJointHeadInterface PipelineResetCoherence IMStrictCheckerOwnerWindow.
Module IMCExceptionOrdinaryBankStep.


















Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem actual_next_rf choices inputs initial before after records events
 (joint:IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCExceptionRFTurn.IMCExceptionRFTurn.turn choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 ledger_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)events ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 IMCExceptionRouting.IMCExceptionRouting.routing choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 IMCExceptionRFWeakJointRFComponent.IMCExceptionRFWeakJointRFComponent.div_at after ->IMCExceptionRFWeakJointRFComponent.IMCExceptionRFWeakJointRFComponent.observed_canonical choices inputs initial ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))).
Proof.
 move=>Init Along Domain Past Link Eval Ledger Previous Compatible Div Formats Reset.
 case Checker:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after))=>[owner|].
 - have [Frontier _]:=IMCExceptionObservedHead.IMCExceptionObservedHead.frontier_at_checker _ _ _ _ _ _ joint owner Past Link Eval Compatible Reset Checker.
   have Joint:IMWeakPCFrontier.IMWeakPCFrontier.weak_joint(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before).
   { split;first exact Previous. move=>Clear. exact Frontier. }
   have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Eval.
   have Canonical:=Formats after _ Future Reset.
   exact(IMCExceptionRFWeakJointRFComponent.IMCExceptionRFWeakJointRFComponent.actual_next_rf choices inputs initial before after records events Init Along Domain Past Link Eval Ledger Joint(Div Reset)Canonical Reset).
 - exact(IMActualKnownRFProgress.IMActualKnownRFProgress.idle_actual_step choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after events Link Eval Ledger Previous Checker Reset).
Qed.
Theorem actual_next_ledger_and_original_bank choices inputs initial before after records events
 (joint:IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCExceptionRFTurn.IMCExceptionRFTurn.turn choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 ledger_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)events ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 IMCExceptionRouting.IMCExceptionRouting.routing choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 IMCExceptionRFWeakJointRFComponent.IMCExceptionRFWeakJointRFComponent.div_at after ->IMCExceptionRFWeakJointRFComponent.IMCExceptionRFWeakJointRFComponent.observed_canonical choices inputs initial ->
 exists next_events,
 ledger_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices after)next_events /\
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))) /\
 List.Forall(fun row=>GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.original_assert(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number row)choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after))GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows.
Proof.
 move=>Init Along Domain Past Link Eval Ledger Previous Compatible Div Formats.
 have Bank:=actual_next_rf choices inputs initial before after records events joint Init Along Domain Past Link Eval Ledger Previous Compatible Div Formats.
 have[next_events Next]:=IMActualKnownRFProgress.IMActualKnownRFProgress.advance_ledger choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after events Link Eval Ledger.
 exists next_events. split;first exact Next. split;first exact Bank.
 exact(GPRPhaseOriginalResetAssertions.GPRPhaseOriginalResetAssertions.all_from_reset_phase(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)Bank).
Qed.
End IMCExceptionOrdinaryBankStep.
