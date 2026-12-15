From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCWeakJointRFComponent IMActualKnownRFProgress GPRPhaseOriginalResetAssertions IMCPCJointHeadInterface.
From NutProof Require IMCPCHeadBankNextStep IMCPCNetHeadView.
Module IMCPCNetBankNextStep.




















Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* HeadGood and RF below are internal simultaneous induction facts.
   Original full-width comparison and observed DIV/format boundaries remain unchanged. *)
Lemma frontier_at_observed_checker choices inputs initial before after records
 (joint:NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.view choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)owner:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (forall c rest owner,NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells _ _ _ _ joint=c::rest ->NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner c=Some owner ->NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before owner ->NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39(NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected _ _ _ _ joint)) ->
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=Some owner ->NutProof.IMWeakPCFrontier.IMWeakPCFrontier.low_frontier(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before).
Proof.
 move=>Past Link Eval Good Reset Checker.
 exact(NutProof.IMCPCHeadBankNextStep.IMCPCHeadBankNextStep.frontier_at_observed_checker choices inputs initial before after records(NutProof.IMCPCNetHeadView.IMCPCNetHeadView.view_of _ _ _ _ joint)owner Past Link Eval(NutProof.IMCPCNetHeadView.IMCPCNetHeadView.compatible_from_observed_head _ _ _ _ joint Good)Reset Checker).
Qed.
Theorem actual_next_rf choices inputs initial before after records events
 (joint:NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.view choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before):
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 ledger_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)events ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 (forall c rest owner,NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells _ _ _ _ joint=c::rest ->NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner c=Some owner ->NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before owner ->NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39(NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected _ _ _ _ joint)) ->
 NutProof.IMCWeakJointRFComponent.IMCWeakJointRFComponent.div_admissible choices inputs initial ->NutProof.IMCWeakJointRFComponent.IMCWeakJointRFComponent.observed_canonical choices inputs initial ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))).
Proof.
 move=>Init Along Domain Past Link Eval Ledger Previous Good Div Formats.
 exact(NutProof.IMCPCHeadBankNextStep.IMCPCHeadBankNextStep.actual_next_rf choices inputs initial before after records events(NutProof.IMCPCNetHeadView.IMCPCNetHeadView.view_of _ _ _ _ joint)Init Along Domain Past Link Eval Ledger Previous(NutProof.IMCPCNetHeadView.IMCPCNetHeadView.compatible_from_observed_head _ _ _ _ joint Good)Div Formats).
Qed.
Theorem actual_next_ledger_and_original_bank choices inputs initial before after records events
 (joint:NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.view choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before):
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 ledger_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)events ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 (forall c rest owner,NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells _ _ _ _ joint=c::rest ->NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner c=Some owner ->NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before owner ->NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39(NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected _ _ _ _ joint)) ->
 NutProof.IMCWeakJointRFComponent.IMCWeakJointRFComponent.div_admissible choices inputs initial ->NutProof.IMCWeakJointRFComponent.IMCWeakJointRFComponent.observed_canonical choices inputs initial ->
 exists next_events,
 ledger_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices after)next_events /\
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))) /\
 List.Forall(fun row=>NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.original_assert(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number row)choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after))NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows.
Proof.
 move=>Init Along Domain Past Link Eval Ledger Previous Good Div Formats.
 exact(NutProof.IMCPCHeadBankNextStep.IMCPCHeadBankNextStep.actual_next_ledger_and_original_bank choices inputs initial before after records events(NutProof.IMCPCNetHeadView.IMCPCNetHeadView.view_of _ _ _ _ joint)Init Along Domain Past Link Eval Ledger Previous(NutProof.IMCPCNetHeadView.IMCPCNetHeadView.compatible_from_observed_head _ _ _ _ joint Good)Div Formats).
Qed.
End IMCPCNetBankNextStep.
