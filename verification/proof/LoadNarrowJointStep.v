From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadConsumedNarrowReferenceRead LoadSynchronizedNarrowEffects LoadNarrowRFWriteCompatibility ReferenceNarrowReadReady ReferenceNarrowDestination ReferenceNarrowLoadDataMasks RFPhaseBitwiseWritebackStep LoadConsumedReceiptOwner LoadNarrowReferenceReceiptRead LoadSelectedNarrowRecordedInstruction LoadSynchronizedReceiptExecution ReferenceNarrowLoadOperandSum ReferenceNarrowLoadDataShape DUTLoadNarrowFormatSelect.
Module LoadNarrowJointStep.





















Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.









Theorem actual_joint_step kind choices inputs initial current captured value tail next_inputs next_states
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs next_states)events:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs false=Some next_states ->
 is_zero(Store.acc(NutProof.ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.guard kind)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))) ->
 NutProof.LoadConsumedReceiptOwner.LoadConsumedReceiptOwner.pending_consumed_receipt choices inputs initial current captured ->
 NutProof.LoadSynchronizedNarrowEffects.LoadSynchronizedNarrowEffects.observation_control choices inputs initial current captured ->
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
Proof.
 move=>Initialize Along Execution Ledger Evaluate Selected IH Boundary Control Reset.
 have[owner[issue[Token[Recorded[WB[Read[Low RefData]]]]]]]:=NutProof.LoadConsumedNarrowReferenceRead.LoadConsumedNarrowReferenceRead.actual_consumed_reference_data kind choices inputs initial current captured value tail next_inputs next_states after events Initialize Along Execution Ledger Evaluate Selected IH Boundary.
 have[Data[WEN RD]]:=NutProof.LoadSynchronizedNarrowEffects.LoadSynchronizedNarrowEffects.actual_narrow_effects kind choices inputs initial current captured value tail next_inputs next_states after events owner Initialize Along Execution Ledger Evaluate Selected Token WB Control.
 have Ready:=ReferenceNarrowReadReady.ReferenceNarrowReadReady.actual_read_ready after kind Selected Read.
 have RDWidth:size(Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))= 5.
 { by rewrite(ReferenceNarrowDestination.ReferenceNarrowDestination.actual_field kind after Selected)size_extract. }
 have ValueWidth:size(NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate kind(NutProof.ReferenceLDDataShape.ReferenceLDDataShape.read_shift(NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)value))= 64:=NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate_size kind _.
 have LowValue:low 64(NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate kind(NutProof.ReferenceLDDataShape.ReferenceLDDataShape.read_shift(NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)value))=NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate kind(NutProof.ReferenceLDDataShape.ReferenceLDDataShape.read_shift(NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)value)by rewrite -{1}ValueWidth low_size.
 move=>p d DMember RMember Index.
 apply(proj2(NutProof.LoadNarrowRFWriteCompatibility.LoadNarrowRFWriteCompatibility.actual_lane_iff kind choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs next_states
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events Ledger(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)after p d Evaluate Selected IH DMember RMember Index)).
 unfold NutProof.LoadNarrowRFWriteCompatibility.LoadNarrowRFWriteCompatibility.lane_criterion.
 rewrite -(ReferenceNarrowLoadDataMasks.ReferenceNarrowLoadDataMasks.actual_response_leaf after kind)RefData Data(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ ValueWidth)LowValue.
 have Match:=RFPhaseBitwiseWritebackStep.RFPhaseBitwiseWritebackStep.destination_match(Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p)RDWidth
  (RFPhaseBitwiseWritebackStep.RFPhaseBitwiseWritebackStep.lane_bound p DMember).
 have Selection:NutProof.LoadNarrowRFWriteCompatibility.LoadNarrowRFWriteCompatibility.dut_selected p(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==to_nat(Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))).
 { unfold NutProof.LoadNarrowRFWriteCompatibility.LoadNarrowRFWriteCompatibility.dut_selected. rewrite WEN RD.
   change((Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)==from_nat 5(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p))=(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==to_nat(Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)))). exact Match. }
 rewrite Selection /NutProof.LoadNarrowRFWriteCompatibility.LoadNarrowRFWriteCompatibility.reference_selected Ready /=.
 unfold NutProof.MisaRFWriteCompatibility.MisaRFWriteCompatibility.compatible. rewrite Reset.
 case:(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==to_nat(Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)));[reflexivity|exact Logic.I].
Qed.
End LoadNarrowJointStep.
Print Assumptions LoadNarrowJointStep.actual_joint_step.
