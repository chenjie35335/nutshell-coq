From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCWeakJointRFComponent IMActualKnownRFProgress GPRPhaseOriginalResetAssertions IMCPCJointHeadInterface PipelineResetCoherence IMStrictCheckerOwnerWindow.
Module IMCPCHeadBankNextStep.


















Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Lemma frontier_at_observed_checker choices inputs initial before after records
 (joint:NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.view choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)owner:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (forall c,List.In c(NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells _ _ _ _ joint) ->NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.observed_raw_compatibility choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before c) ->
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=Some owner ->NutProof.IMWeakPCFrontier.IMWeakPCFrontier.low_frontier(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before).
Proof.
 move=>Past Link Eval Compatible Reset Checker.
 have Future:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Eval.
 have WBReset:is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
 { move:Checker. rewrite(NutProof.IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.checker_tokens _ _ _ _ _ Link).
   case Z:(is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))));first by intros.
   discriminate. }
 have WB:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner by move:Checker;rewrite(NutProof.IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.checker_tokens _ _ _ _ _ Link)WBReset.
 have Core:is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
 { have[_ Same]:=@PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before).
   by rewrite -Same. }
 have Demand:NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before owner.
 { exists after. eexists. exact(conj Future(conj Link(conj Checker Reset))). }
 have OwnerPC:=NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.observed_writeback_pc choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before joint owner Core WB Demand Compatible.
 have RefMatch:=NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected_reference _ _ _ _ joint.
 have Frontier:NutProof.IMWeakPCFrontier.IMWeakPCFrontier.low_frontier(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before).
 { move=>other Slot. rewrite OwnerPC. exact RefMatch. }
 exact Frontier.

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
 (forall c,List.In c(NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells _ _ _ _ joint) ->NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.observed_raw_compatibility choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before c) ->
 NutProof.IMCWeakJointRFComponent.IMCWeakJointRFComponent.div_admissible choices inputs initial ->NutProof.IMCWeakJointRFComponent.IMCWeakJointRFComponent.observed_canonical choices inputs initial ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))).
Proof.
 move=>Init Along Domain Past Link Eval Ledger Previous Compatible Div Formats Reset.
 case Checker:(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after))=>[owner|].
 - have Frontier:=frontier_at_observed_checker choices inputs initial before after records joint owner Past Link Eval Compatible Reset Checker.
   have Joint:NutProof.IMWeakPCFrontier.IMWeakPCFrontier.weak_joint(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before).
   { split;first exact Previous. move=>Clear. exact Frontier. }
   have Future:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Eval.
   have Canonical:=Formats after _ Future Reset.
   exact(NutProof.IMCWeakJointRFComponent.IMCWeakJointRFComponent.actual_next_rf choices inputs initial before after records events Init Along Domain Past Link Eval Ledger Joint(Div after _ Future Reset)Canonical Reset).
 - exact(NutProof.IMActualKnownRFProgress.IMActualKnownRFProgress.idle_actual_step choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after events Link Eval Ledger Previous Checker Reset).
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
 (forall c,List.In c(NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells _ _ _ _ joint) ->NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.observed_raw_compatibility choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before c) ->
 NutProof.IMCWeakJointRFComponent.IMCWeakJointRFComponent.div_admissible choices inputs initial ->NutProof.IMCWeakJointRFComponent.IMCWeakJointRFComponent.observed_canonical choices inputs initial ->
 exists next_events,
 ledger_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices after)next_events /\
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))) /\
 List.Forall(fun row=>NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.original_assert(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number row)choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after))NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows.
Proof.
 move=>Init Along Domain Past Link Eval Ledger Previous Compatible Div Formats.
 have Bank:=actual_next_rf choices inputs initial before after records events joint Init Along Domain Past Link Eval Ledger Previous Compatible Div Formats.
 have[next_events Next]:=NutProof.IMActualKnownRFProgress.IMActualKnownRFProgress.advance_ledger choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after events Link Eval Ledger.
 exists next_events. split;first exact Next. split;first exact Bank.
 exact(GPRPhaseOriginalResetAssertions.GPRPhaseOriginalResetAssertions.all_from_reset_phase(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)Bank).
Qed.
End IMCPCHeadBankNextStep.
