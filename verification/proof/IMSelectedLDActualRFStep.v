From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadLDConditionalLocalStep IMNoExceptionLoadObservationControl IMSelectedLoadStrictDataHead IMStrictLinkedCheckerWindow LoadNarrowReferenceReadKnownWB ReferenceNarrowLoadOperandSum ReferenceNarrowLoadDataShape DUTLoadNarrowFormatSelect.
Module IMSelectedLDActualRFStep.
Module Head:=IMSelectedLoadStrictDataHead.IMSelectedLoadStrictDataHead.
Module Window:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.
Module Read:=LoadNarrowReferenceReadKnownWB.LoadNarrowReferenceReadKnownWB.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Load:=ReferenceIMLoadSelection.ReferenceIMLoadSelection.
Module K:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Module NS:=ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.
Module Shape:=ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.
Module Calc:=DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.
Module LD:=ReferenceLDDataShape.ReferenceLDDataShape.
Module Address:=DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Module LocalStep:=LoadLDConditionalLocalStep.LoadLDConditionalLocalStep.
Module Control:=IMNoExceptionLoadObservationControl.IMNoExceptionLoadObservationControl.
Module Age:=LoadDepartedBirthTimestamp.LoadDepartedBirthTimestamp.
Module Back:=EXIssueSurvivalWindow.EXIssueSurvivalWindow.
Module Trap:=IMNoExceptionMemoryTrapSupports.IMNoExceptionMemoryTrapSupports.
Theorem actual_joint_step choices inputs initial before after records events:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 ledger_history choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)(P.stores choices before)events ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->RF.state_relation(V.view_state(P.actual choices before))) ->
 is_zero(Store.acc 28347%num(A.lane_store(P.actual choices after)))=false ->is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 RF.state_relation(V.view_state(P.actual choices after)).
Proof.
 move=>Initialize Along Domain Past Link Evaluate Ledger IH Selected Reset.
 have Bound:3<7 by reflexivity.
 have[owner[issue[captured[value[Records[Token[WB RecordedAfter]]]]]]]:=Head.actual_head choices inputs initial before after records 3 Initialize Along Domain Past Link Evaluate Bound Selected Reset.
 have Guard:LoadLDConditionalNormalCompletion.LoadLDConditionalNormalCompletion.head_overlap_trap_clear choices inputs initial before captured owner.
 { move=>birth Born Entry Normal Accepted Departed.
   have Older:=Age.captured_owner_older_incoming Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)birth before captured owner Born Entry Token.
   have Present:Back.present owner(P.tokens choices before)by right;left;exact WB.
   have[_ Clear]:=Control.link_present_back Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)birth before owner Born ltac:(lia)Present.
   have Reach:=Control.reached Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)birth(PF.link_left_execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)birth before Born).
   exact(Trap.reached_trap_clear choices inputs initial(P.cycle choices birth)(Control.store birth)Initialize Domain Reach Clear).
 }
 have[reference[ReferenceStore ReferenceState]]:=Window.next_view choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Cycle:=PF.link_cycle Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Eval:=Evaluate. rewrite Cycle in Eval.
 have Active:is_zero(Store.acc 28347%num(A.lane_store reference))=false by rewrite ReferenceStore.
 rewrite Records in Past.
 have[_ Related]:=LocalStep.actual_rf_step choices inputs initial before captured value[::](P.inputs choices after)(P.states choices after)reference events owner Initialize Along Past Ledger Eval Active IH Token WB Guard.
 rewrite ReferenceStore Reset in Related. rewrite ReferenceState in Related. exact Related.
Qed.
Print Assumptions actual_joint_step.
End IMSelectedLDActualRFStep.
