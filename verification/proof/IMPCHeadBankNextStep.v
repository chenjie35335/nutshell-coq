From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMObservedDIVCommitBoundary IMActualAllLoadsRFProgress GPRPhaseOriginalResetAssertions IMPCJointHeadInterface IMPCExpectedCursorQuietStep PCOriginalComparisonView PC45ObservedFormatBoundary PipelineResetCoherence IMStrictLinkedCheckerWindow.
Module IMPCHeadBankNextStep.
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
Lemma frontier_at_observed_checker choices inputs initial before after records
 (joint:Head.view choices initial(Prefix.samples inputs)before)owner:
 S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 (forall c,List.In c(Head.cells _ _ _ _ joint) ->J.observed_raw_compatibility choices initial(Prefix.samples inputs)before c) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 T.checker_token(P.tokens choices after)=Some owner ->W.low_frontier(P.actual choices before)(P.tokens choices before).
Proof.
 move=>Past Link Eval Compatible Reset Checker.
 have Future:=S.next choices initial(Prefix.samples inputs)before after records Past Link Eval.
 have WBReset:is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before)))=true.
 { move:Checker. rewrite(Window.checker_tokens _ _ _ _ _ Link).
   case Z:(is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before))));first by intros.
   discriminate. }
 have WB:T.wb_token(P.tokens choices before)=Some owner by move:Checker;rewrite(Window.checker_tokens _ _ _ _ _ Link)WBReset.
 have Core:is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true.
 { have[_ Same]:=@PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(F.Cycle(P.cycle choices before))(P.previous choices before)(P.inputs choices before)(P.states choices before)(P.actual choices before).
   by rewrite -Same. }
 have Demand:J.wb_observed choices initial(Prefix.samples inputs)before owner.
 { exists after. eexists. exact(conj Future(conj Link(conj Checker Reset))). }
 have OwnerPC:=Head.observed_writeback_pc choices initial(Prefix.samples inputs)before joint owner Core WB Demand Compatible.
 have RefMatch:=Head.expected_reference _ _ _ _ joint.
 have Frontier:W.low_frontier(P.actual choices before)(P.tokens choices before).
 { move=>other Slot. rewrite OwnerPC. exact RefMatch. }
 exact Frontier.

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
 (forall c,List.In c(Head.cells _ _ _ _ joint) ->J.observed_raw_compatibility choices initial(Prefix.samples inputs)before c) ->
 Boundary.observed_boundary choices inputs initial ->Format.observed_format choices inputs initial ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->RF.state_relation(V.view_state(P.actual choices after))).
Proof.
 move=>Init Along Domain Past Link Eval Ledger Previous Compatible Div Formats Reset.
 case Checker:(T.checker_token(P.tokens choices after))=>[owner|].
 - have Frontier:=frontier_at_observed_checker choices inputs initial before after records joint owner Past Link Eval Compatible Reset Checker.
   have Joint:W.weak_joint(P.actual choices before)(P.tokens choices before).
   { split;first exact Previous. move=>Clear. exact Frontier. }
   have Future:=S.next choices initial(Prefix.samples inputs)before after records Past Link Eval.
   have Canonical:=Format.canonical_writes_from_observation after(Formats after _ Future)Reset.
   exact(Boundary.actual_next_rf choices inputs initial before after records events Init Along Domain Past Link Eval Ledger Joint(Div after _ Future)Canonical Reset).
 - exact(Progress.idle_actual_step choices initial(Prefix.samples inputs)before after events Link Eval Ledger Previous Checker Reset).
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
 (forall c,List.In c(Head.cells _ _ _ _ joint) ->J.observed_raw_compatibility choices initial(Prefix.samples inputs)before c) ->
 Boundary.observed_boundary choices inputs initial ->Format.observed_format choices inputs initial ->
 exists next_events,
 ledger_history choices(P.cycle choices after)(P.states choices after)(P.tokens choices after)(P.stores choices after)next_events /\
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->RF.state_relation(V.view_state(P.actual choices after))) /\
 List.Forall(fun row=>Bindings.original_assert(Bindings.number row)choices(F.Cycle(P.cycle choices after))(P.states choices after))Bindings.rows.
Proof.
 move=>Init Along Domain Past Link Eval Ledger Previous Compatible Div Formats.
 have Bank:=actual_next_rf choices inputs initial before after records events joint Init Along Domain Past Link Eval Ledger Previous Compatible Div Formats.
 have[next_events Next]:=Progress.advance_ledger choices initial(Prefix.samples inputs)before after events Link Eval Ledger.
 exists next_events. split;first exact Next. split;first exact Bank.
 exact(GPRPhaseOriginalResetAssertions.GPRPhaseOriginalResetAssertions.all_from_reset_phase(P.actual choices after)Bank).
Qed.
End IMPCHeadBankNextStep.
