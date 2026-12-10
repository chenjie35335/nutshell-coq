From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMObservedDIVCommitBoundary IMActualAllLoadsRFProgress GPRPhaseOriginalResetAssertions IMPCJointHeadInterface IMPCExpectedCursorQuietStep PCOriginalComparisonView PC45ObservedFormatBoundary PipelineResetCoherence IMStrictLinkedCheckerWindow.
From NutProof Require IMPCHeadBankNextStep IMPCNetHeadView.
Module IMPCNetBankNextStep.
Module Old:=IMPCHeadBankNextStep.IMPCHeadBankNextStep.
Module Net:=IMPCNetHeadView.IMPCNetHeadView.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module Head:=IMPCJointHeadInterface.IMPCJointHeadInterface.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module X:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Enable:=PC45ActualEnable.PC45ActualEnable.
Module Format:=PC45ObservedFormatBoundary.PC45ObservedFormatBoundary.
Module Comparison:=PCOriginalComparisonView.PCOriginalComparisonView.
Module Window:=IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.
Module Linked:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.
Module Quiet:=IMPCExpectedCursorQuietStep.IMPCExpectedCursorQuietStep.
Module W:=IMWeakPCFrontier.IMWeakPCFrontier.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Module Boundary:=IMObservedDIVCommitBoundary.IMObservedDIVCommitBoundary.
Module Progress:=IMActualAllLoadsRFProgress.IMActualAllLoadsRFProgress.
Module Bindings:=GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* HeadGood and RF below are internal simultaneous induction facts.
   Original full-width comparison and observed DIV/format boundaries remain unchanged. *)
Lemma frontier_at_observed_checker choices inputs initial before after records
 (joint:Head.view choices initial(Prefix.samples inputs)before)owner:
 S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 (forall c rest owner,Head.cells _ _ _ _ joint=c::rest ->J.cell_owner c=Some owner ->J.wb_observed choices initial(Prefix.samples inputs)before owner ->J.cell_pc c=low 39(Head.expected _ _ _ _ joint)) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 T.checker_token(P.tokens choices after)=Some owner ->W.low_frontier(P.actual choices before)(P.tokens choices before).
Proof.
 move=>Past Link Eval Good Reset Checker.
 exact(Old.frontier_at_observed_checker choices inputs initial before after records(Net.view_of _ _ _ _ joint)owner Past Link Eval(Net.compatible_from_observed_head _ _ _ _ joint Good)Reset Checker).
Qed.
Theorem actual_next_rf choices inputs initial before after records events
 (joint:Head.view choices initial(Prefix.samples inputs)before):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(Prefix.samples inputs) ->
 S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 ledger_history choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)(P.stores choices before)events ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->RF.state_relation(V.view_state(P.actual choices before))) ->
 (forall c rest owner,Head.cells _ _ _ _ joint=c::rest ->J.cell_owner c=Some owner ->J.wb_observed choices initial(Prefix.samples inputs)before owner ->J.cell_pc c=low 39(Head.expected _ _ _ _ joint)) ->
 Boundary.observed_boundary choices inputs initial ->Format.observed_format choices inputs initial ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->RF.state_relation(V.view_state(P.actual choices after))).
Proof.
 move=>Init Along Domain Past Link Eval Ledger Previous Good Div Formats.
 exact(Old.actual_next_rf choices inputs initial before after records events(Net.view_of _ _ _ _ joint)Init Along Domain Past Link Eval Ledger Previous(Net.compatible_from_observed_head _ _ _ _ joint Good)Div Formats).
Qed.
Theorem actual_next_ledger_and_original_bank choices inputs initial before after records events
 (joint:Head.view choices initial(Prefix.samples inputs)before):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(Prefix.samples inputs) ->
 S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 ledger_history choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)(P.stores choices before)events ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->RF.state_relation(V.view_state(P.actual choices before))) ->
 (forall c rest owner,Head.cells _ _ _ _ joint=c::rest ->J.cell_owner c=Some owner ->J.wb_observed choices initial(Prefix.samples inputs)before owner ->J.cell_pc c=low 39(Head.expected _ _ _ _ joint)) ->
 Boundary.observed_boundary choices inputs initial ->Format.observed_format choices inputs initial ->
 exists next_events,
 ledger_history choices(P.cycle choices after)(P.states choices after)(P.tokens choices after)(P.stores choices after)next_events /\
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->RF.state_relation(V.view_state(P.actual choices after))) /\
 List.Forall(fun row=>Bindings.original_assert(Bindings.number row)choices(F.Cycle(P.cycle choices after))(P.states choices after))Bindings.rows.
Proof.
 move=>Init Along Domain Past Link Eval Ledger Previous Good Div Formats.
 exact(Old.actual_next_ledger_and_original_bank choices inputs initial before after records events(Net.view_of _ _ _ _ joint)Init Along Domain Past Link Eval Ledger Previous(Net.compatible_from_observed_head _ _ _ _ joint Good)Div Formats).
Qed.
End IMPCNetBankNextStep.
