From NutProof Require IMCNoExceptionExecutionDomain.
From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadLDConditionalLocalStep IMCCompressedLoadObservationControl IMCSelectedLoadStrictDataHead IMStrictLinkedCheckerWindow LoadNarrowReferenceReadKnownWB ReferenceNarrowLoadOperandSum ReferenceNarrowLoadDataShape DUTLoadNarrowFormatSelect.
Module IMCSelectedLDActualRFStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem actual_joint_step choices inputs initial before after records events:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 ledger_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)events ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 is_zero(Store.acc 28347%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
Proof.
 move=>Initialize Along Domain Past Link Evaluate Ledger IH Selected Reset.
 have Bound:3<7 by reflexivity.
 have[owner[issue[captured[value[Records[Token[WB RecordedAfter]]]]]]]:=IMCSelectedLoadStrictDataHead.IMCSelectedLoadStrictDataHead.actual_head choices inputs initial before after records 3 Initialize Along Domain Past Link Evaluate Bound Selected Reset.
 have Guard:LoadLDConditionalNormalCompletion.LoadLDConditionalNormalCompletion.head_overlap_trap_clear choices inputs initial before captured owner.
 { move=>birth Born Entry Normal Accepted Departed.
   have Older:=LoadDepartedBirthTimestamp.LoadDepartedBirthTimestamp.captured_owner_older_incoming MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)birth before captured owner Born Entry Token.
   have Present:EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)by right;left;exact WB.
   have[_ Clear]:=IMCCompressedLoadObservationControl.IMCCompressedLoadObservationControl.link_present_back MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)birth before owner Born ltac:(lia)Present.
   have Reach:=IMCCompressedLoadObservationControl.IMCCompressedLoadObservationControl.reached MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)birth(EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_left_execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)birth before Born).
   exact(IMCNoExceptionMemoryTrapSupports.IMCNoExceptionMemoryTrapSupports.reached_trap_clear choices inputs initial(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices birth)(IMCCompressedLoadObservationControl.IMCCompressedLoadObservationControl.store birth)Initialize Domain Reach Clear).
 }
 have[reference[ReferenceStore ReferenceState]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Cycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Eval:=Evaluate. rewrite Cycle in Eval.
 have Active:is_zero(Store.acc 28347%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false by rewrite ReferenceStore.
 rewrite Records in Past.
 have[_ Related]:=LoadLDConditionalLocalStep.LoadLDConditionalLocalStep.actual_rf_step choices inputs initial before captured value[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)reference events owner Initialize Along Past Ledger Eval Active IH Token WB Guard.
 rewrite ReferenceStore Reset in Related. rewrite ReferenceState in Related. exact Related.
Qed.
End IMCSelectedLDActualRFStep.
