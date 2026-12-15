From NutProof Require IMCExceptionRFSelectedLoadStrictDataHead IMCExceptionRFTurn.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMStrictLinkedCheckerWindow LoadNarrowReferenceReadKnownWB ReferenceNarrowLoadOperandSum ReferenceNarrowLoadDataShape DUTLoadNarrowFormatSelect.
Module IMCExceptionRFSelectedNarrowActualReferenceData.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Lemma guard_kind kind:ReferenceIMLoadSelection.ReferenceIMLoadSelection.guard(DUTLoadFormatGuards.DUTLoadFormatGuards.code kind)=ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.guard kind.
Proof. destruct kind;reflexivity. Qed.
Theorem actual_reference_data kind choices inputs initial before after records events:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCExceptionRFTurn.IMCExceptionRFTurn.turn choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 ledger_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)events ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 is_zero(Store.acc(ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.guard kind)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->
 exists owner issue captured value,records=[::(Some captured,value)] /\EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before owner=Some issue /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner /\
 is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false /\low 3(Store.acc(ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.address kind)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=low 3(DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured) /\
 Store.acc(ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.leaf kind)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate kind(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)value).
Proof.
 move=>Initialize Along Domain Past Link Evaluate Ledger IH Selected Reset.
 have SelectedLoad:is_zero(Store.acc(ReferenceIMLoadSelection.ReferenceIMLoadSelection.guard(DUTLoadFormatGuards.DUTLoadFormatGuards.code kind))(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false by rewrite guard_kind.
 have Bound:DUTLoadFormatGuards.DUTLoadFormatGuards.code kind<7 by destruct kind;reflexivity.
 have[head_owner[head_issue[captured[value[Records[Token[WB RecordedAfter]]]]]]]:=IMCExceptionRFSelectedLoadStrictDataHead.IMCExceptionRFSelectedLoadStrictDataHead.actual_head choices inputs initial before after records(DUTLoadFormatGuards.DUTLoadFormatGuards.code kind)Initialize Along Domain Past Link Evaluate Bound SelectedLoad Reset.
 rewrite Records in Past.
 have[reference[ReferenceStore _]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Cycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Eval:=Evaluate. rewrite Cycle in Eval.
 have Active:is_zero(Store.acc(ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.guard kind)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false by rewrite ReferenceStore.
 have SameOwner:forall owner,EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner.
 { move=>owner Match. rewrite Token in Match. injection Match as Same. subst owner. exact WB. }
 have[owner[issue[Token0[At[WB0[Ready[Low Data]]]]]]]:=LoadNarrowReferenceReadKnownWB.LoadNarrowReferenceReadKnownWB.actual_reference_data kind choices inputs initial before captured value[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)reference events Initialize Along Past Ledger Eval Active IH SameOwner.
 exists owner,issue,captured,value. split;first exact Records. split;first exact Token0. split;first exact At. split;first exact WB0.
 rewrite ReferenceStore in Ready,Low,Data. exact(conj Ready(conj Low Data)).
Qed.
End IMCExceptionRFSelectedNarrowActualReferenceData.
