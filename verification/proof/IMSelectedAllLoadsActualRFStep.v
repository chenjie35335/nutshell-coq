From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMSelectedLDActualRFStep IMSelectedNarrowActualRFStep LoadLDConditionalLocalStep IMNoExceptionLoadObservationControl IMSelectedLoadStrictDataHead IMStrictLinkedCheckerWindow LoadNarrowReferenceReadKnownWB ReferenceNarrowLoadOperandSum ReferenceNarrowLoadDataShape DUTLoadNarrowFormatSelect.
Module IMSelectedAllLoadsActualRFStep.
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
Module Full:=IMSelectedLDActualRFStep.IMSelectedLDActualRFStep.
Module Narrow:=IMSelectedNarrowActualRFStep.IMSelectedNarrowActualRFStep.
Theorem actual_joint_step n choices inputs initial before after records events:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 ledger_history choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)(P.stores choices before)events ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->RF.state_relation(V.view_state(P.actual choices before))) ->
 n<7 ->is_zero(Store.acc(Load.guard n)(A.lane_store(P.actual choices after)))=false ->is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 RF.state_relation(V.view_state(P.actual choices after)).
Proof.
 move=>Initialize Along Domain Past Link Evaluate Ledger IH Bound Selected Reset.
 destruct n as[|[|[|[|[|[|[|n]]]]]]];try discriminate Bound.
 - exact(Narrow.actual_joint_step K.SignedByte choices inputs initial before after records events Initialize Along Domain Past Link Ledger Evaluate Selected IH Reset).
 - exact(Narrow.actual_joint_step K.SignedHalf choices inputs initial before after records events Initialize Along Domain Past Link Ledger Evaluate Selected IH Reset).
 - exact(Narrow.actual_joint_step K.SignedWord choices inputs initial before after records events Initialize Along Domain Past Link Ledger Evaluate Selected IH Reset).
 - exact(Full.actual_joint_step choices inputs initial before after records events Initialize Along Domain Past Link Evaluate Ledger IH Selected Reset).
 - exact(Narrow.actual_joint_step K.UnsignedByte choices inputs initial before after records events Initialize Along Domain Past Link Ledger Evaluate Selected IH Reset).
 - exact(Narrow.actual_joint_step K.UnsignedHalf choices inputs initial before after records events Initialize Along Domain Past Link Ledger Evaluate Selected IH Reset).
 - exact(Narrow.actual_joint_step K.UnsignedWord choices inputs initial before after records events Initialize Along Domain Past Link Ledger Evaluate Selected IH Reset).
Qed.
Print Assumptions actual_joint_step.
End IMSelectedAllLoadsActualRFStep.
