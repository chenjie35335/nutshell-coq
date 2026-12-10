From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMSelectedLoadStrictDataHead IMStrictLinkedCheckerWindow LoadNarrowReferenceReadKnownWB ReferenceNarrowLoadOperandSum ReferenceNarrowLoadDataShape DUTLoadNarrowFormatSelect.
Module IMSelectedNarrowActualReferenceData.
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
Lemma guard_kind kind:Load.guard(K.code kind)=NS.guard kind.
Proof. destruct kind;reflexivity. Qed.
Theorem actual_reference_data kind choices inputs initial before after records events:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 ledger_history choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)(P.stores choices before)events ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->RF.state_relation(V.view_state(P.actual choices before))) ->
 is_zero(Store.acc(NS.guard kind)(A.lane_store(P.actual choices after)))=false ->is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 exists owner issue captured value,records=[::(Some captured,value)] /\J.capture_token captured=Some owner /\P.stores choices before owner=Some issue /\T.wb_token(P.tokens choices before)=Some owner /\
 is_zero(Store.acc 8781%num(A.lane_store(P.actual choices after)))=false /\low 3(Store.acc(Shape.address kind)(A.lane_store(P.actual choices after)))=low 3(Address.captured_address captured) /\
 Store.acc(Shape.leaf kind)(A.lane_store(P.actual choices after))=Calc.calculate kind(LD.read_shift(Address.captured_address captured)value).
Proof.
 move=>Initialize Along Domain Past Link Evaluate Ledger IH Selected Reset.
 have SelectedLoad:is_zero(Store.acc(Load.guard(K.code kind))(A.lane_store(P.actual choices after)))=false by rewrite guard_kind.
 have Bound:K.code kind<7 by destruct kind;reflexivity.
 have[head_owner[head_issue[captured[value[Records[Token[WB RecordedAfter]]]]]]]:=Head.actual_head choices inputs initial before after records(K.code kind)Initialize Along Domain Past Link Evaluate Bound SelectedLoad Reset.
 rewrite Records in Past.
 have[reference[ReferenceStore _]]:=Window.next_view choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Cycle:=PF.link_cycle Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Eval:=Evaluate. rewrite Cycle in Eval.
 have Active:is_zero(Store.acc(NS.guard kind)(A.lane_store reference))=false by rewrite ReferenceStore.
 have SameOwner:forall owner,J.capture_token captured=Some owner ->T.wb_token(P.tokens choices before)=Some owner.
 { move=>owner Match. rewrite Token in Match. injection Match as Same. subst owner. exact WB. }
 have[owner[issue[Token0[At[WB0[Ready[Low Data]]]]]]]:=Read.actual_reference_data kind choices inputs initial before captured value[::](P.inputs choices after)(P.states choices after)reference events Initialize Along Past Ledger Eval Active IH SameOwner.
 exists owner,issue,captured,value. split;first exact Records. split;first exact Token0. split;first exact At. split;first exact WB0.
 rewrite ReferenceStore in Ready,Low,Data. exact(conj Ready(conj Low Data)).
Qed.
Print Assumptions actual_reference_data.
End IMSelectedNarrowActualReferenceData.
