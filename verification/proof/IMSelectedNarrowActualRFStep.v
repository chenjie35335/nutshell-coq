From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require IMSelectedNarrowActualReferenceData IMStrictLinkedCheckerWindow IMNoExceptionLoadObservationControl LoadConsumedNarrowReferenceRead LoadSynchronizedNarrowEffects LoadNarrowRFWriteCompatibility ReferenceNarrowReadReady ReferenceNarrowDestination ReferenceNarrowLoadDataMasks RFPhaseBitwiseWritebackStep LoadConsumedReceiptOwner LoadNarrowReferenceReceiptRead LoadSelectedNarrowRecordedInstruction LoadSynchronizedReceiptExecution ReferenceNarrowLoadOperandSum ReferenceNarrowLoadDataShape DUTLoadNarrowFormatSelect.
Module IMSelectedNarrowActualRFStep.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module E:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module H:=LoadDataReceiptHistory.LoadDataReceiptHistory.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module O:=DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.
Module K:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Module NS:=ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.
Module Shape:=ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.
Module N:=DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.
Module Read:=LoadNarrowReferenceReceiptRead.LoadNarrowReferenceReceiptRead.
Module Owner:=LoadConsumedReceiptOwner.LoadConsumedReceiptOwner.
Module Select:=LoadSelectedNarrowRecordedInstruction.LoadSelectedNarrowRecordedInstruction.
Module LD:=ReferenceLDDataShape.ReferenceLDDataShape.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Module RefRead:=LoadConsumedNarrowReferenceRead.LoadConsumedNarrowReferenceRead.
Module Effects:=LoadSynchronizedNarrowEffects.LoadSynchronizedNarrowEffects.
Module Comp:=LoadNarrowRFWriteCompatibility.LoadNarrowRFWriteCompatibility.
Module Math:=MisaRFWriteCompatibility.MisaRFWriteCompatibility.
Module L:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module DM:=DUTRFSharedMetadata.DUTRFSharedMetadata.
Module RM:=ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.
Module RB:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Module ActualRead:=IMSelectedNarrowActualReferenceData.IMSelectedNarrowActualReferenceData.
Module Window:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.
Module Control:=IMNoExceptionLoadObservationControl.IMNoExceptionLoadObservationControl.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Theorem actual_joint_step kind choices inputs initial current next records events:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current next ->
 ledger_history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)events ->
 R.eval_module choices(F.Cycle(P.cycle choices next))1[::lo_module_0]0%num[::](P.states choices current)(P.inputs choices next)false=Some(P.states choices next) ->
 is_zero(Store.acc(NS.guard kind)(A.lane_store(P.actual choices next)))=false ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))=true ->RF.state_relation(V.view_state(P.actual choices current))) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices next)))=true ->RF.state_relation(V.view_state(P.actual choices next)).
Proof.
 move=>Initialize Along Domain Execution Link Ledger Evaluate Selected IH Reset.
 have[owner[issue[captured[value[Records[Token[Recorded[WB[Read[Low RefData]]]]]]]]]]:=ActualRead.actual_reference_data kind choices inputs initial current next records events Initialize Along Domain Execution Link Evaluate Ledger IH Selected Reset.
 have[after[StoreAfter StateAfter]]:=Window.next_view choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current next Link.
 have Cycle:=PF.link_cycle Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current next Link.
 have Eval:=Evaluate. rewrite Cycle in Eval.
 have Active:is_zero(Store.acc(NS.guard kind)(A.lane_store after))=false by rewrite StoreAfter.
 have[reset_owner[_ CurrentReset]]:=Select.selected_owner_reset kind choices(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.inputs choices next)(P.states choices next)(P.tokens choices current)(P.stores choices current)events Ledger(P.actual choices current)after Eval Active.
 have Observation:=Control.actual_control choices inputs initial current next captured owner Initialize Domain Link Token WB CurrentReset Reset.
 rewrite Records in Execution.
 have[Data[WEN RD]]:=Effects.actual_narrow_effects kind choices inputs initial current captured value[::](P.inputs choices next)(P.states choices next)after events owner Initialize Along Execution Ledger Eval Active Token WB Observation.
 have Ready:=ReferenceNarrowReadReady.ReferenceNarrowReadReady.actual_read_ready after kind Active ltac:(rewrite StoreAfter;exact Read).
 rewrite -StoreAfter in RefData,Reset.
 rewrite -StateAfter.
 have RDWidth:size(Store.acc 15936%num(A.lane_store after))= 5.
 { by rewrite(ReferenceNarrowDestination.ReferenceNarrowDestination.actual_field kind after Active)size_extract. }
 have ValueWidth:size(N.calculate kind(LD.read_shift(O.captured_address captured)value))= 64:=N.calculate_size kind _.
 have LowValue:low 64(N.calculate kind(LD.read_shift(O.captured_address captured)value))=N.calculate kind(LD.read_shift(O.captured_address captured)value)by rewrite -{1}ValueWidth low_size.
 move=>p d DMember RMember Index.
 apply(proj2(Comp.actual_lane_iff kind choices(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.inputs choices next)(P.states choices next)
  (P.tokens choices current)(P.stores choices current)events Ledger(P.actual choices current)after p d Eval Active IH DMember RMember Index)).
 unfold Comp.lane_criterion.
 rewrite -(ReferenceNarrowLoadDataMasks.ReferenceNarrowLoadDataMasks.actual_response_leaf after kind)RefData Data(L.fit_at_width 64 _ ValueWidth)LowValue.
 have Match:=RFPhaseBitwiseWritebackStep.RFPhaseBitwiseWritebackStep.destination_match(Store.acc 15936%num(A.lane_store after))(L.rf_index p)RDWidth
  (RFPhaseBitwiseWritebackStep.RFPhaseBitwiseWritebackStep.lane_bound p DMember).
 have Selection:Comp.dut_selected p(A.lane_store(P.actual choices current))=(L.rf_index p==to_nat(Store.acc 15936%num(A.lane_store after))).
 { unfold Comp.dut_selected. rewrite WEN RD.
   change((Store.acc 15936%num(A.lane_store after)==from_nat 5(L.rf_index p))=(L.rf_index p==to_nat(Store.acc 15936%num(A.lane_store after)))). exact Match. }
 rewrite Selection /Comp.reference_selected Ready /=.
 unfold Math.compatible. rewrite Reset.
 case:(L.rf_index p==to_nat(Store.acc 15936%num(A.lane_store after)));[reflexivity|exact Logic.I].
Qed.
Print Assumptions actual_joint_step.
End IMSelectedNarrowActualRFStep.
