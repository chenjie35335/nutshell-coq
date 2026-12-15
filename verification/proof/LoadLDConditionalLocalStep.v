From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require LoadLDConditionalEffects LoadLDReferenceAlignedData LoadSynchronizedLDLocalStep.
Module LoadLDConditionalLocalStep.























Definition store {choices}(point:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

(* Reset-aware whole RF closure under the causally localized trap boundary.
   The shared RF relation is used only as the prefix induction hypothesis. *)
Theorem actual_rf_step choices inputs initial current captured value tail next_inputs next_states
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs next_states)events owner:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs false=Some next_states ->
 is_zero(Store.acc 28347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(store current))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))) ->
 NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 NutProof.LoadLDConditionalNormalCompletion.LoadLDConditionalNormalCompletion.head_overlap_trap_clear choices inputs initial current captured owner ->NutProof.LoadSynchronizedLDLocalStep.LoadSynchronizedLDLocalStep.normal_result after.
Proof.
 move=>Initialize Along Execution Ledger Evaluate Selected IH Token WB Guard.
 have[Data[WEN RD]]:=NutProof.LoadLDConditionalEffects.LoadLDConditionalEffects.actual_effects choices inputs initial current captured value tail next_inputs next_states after events owner
  Initialize Along Execution Ledger Evaluate Selected Token WB Guard.
   have History:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.data_history choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
   have CurrentExecution:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.actual_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
   have Trace:=NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
    (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)
    (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)CurrentExecution.
   have Erased:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.erased_labels choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
   have DataTrace:EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
    (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)
    (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase((Some captured,value)::tail))
    (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current).
   { rewrite Erased. exact Trace. }
   have[Aligned[Read[Address RefData]]]:=LoadLDReferenceAlignedData.LoadLDReferenceAlignedData.actual_head_reference_data
    choices inputs initial(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs next_states
    (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)after(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)captured value tail
    (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)owner
    Ledger Initialize Along History DataTrace Evaluate Selected IH Token WB.
   have Widths:=NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.actual_widths choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)
    (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)((Some captured,value)::tail)History.
   have ValueWidth:=List.Forall_inv Widths. change(size value=64)in ValueWidth.
   have Low:low 64 value=value by rewrite -{1}ValueWidth low_size.
   have RDWidth:size(Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))= 5.
   { by rewrite(ReferenceLDDestination.ReferenceLDDestination.actual_field after Selected)size_extract. }
   have LaneEq:forall p d,List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->List.In d NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p=NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d) ->
    (NutProof.LoadSynchronizedLDLocalStep.LoadSynchronizedLDLocalStep.lane_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)p d <->
     if is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))then True else Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=zeros 64).
   { move=>p d DMember RMember Index.
     have Equation:=NutProof.LoadRFWriteCompatibility.LoadRFWriteCompatibility.actual_lane_iff choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)
      (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs next_states(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events Ledger
      (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)after p d Evaluate Selected IH DMember RMember Index.
     unfold NutProof.LoadRFWriteCompatibility.LoadRFWriteCompatibility.lane_criterion in Equation.
     rewrite -(NutProof.ReferenceLDDataShape.ReferenceLDDataShape.actual_leaf after)Data RefData NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !Low in Equation.
     have Match:=RFPhaseBitwiseWritebackStep.RFPhaseBitwiseWritebackStep.destination_match
      (Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p)RDWidth
      (RFPhaseBitwiseWritebackStep.RFPhaseBitwiseWritebackStep.lane_bound p DMember).
     have Select:NutProof.LoadRFWriteCompatibility.LoadRFWriteCompatibility.dut_selected p(store current)=(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==to_nat(Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))).
     { unfold NutProof.LoadRFWriteCompatibility.LoadRFWriteCompatibility.dut_selected. rewrite WEN RD.
       change((Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)==from_nat 5(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p))=(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==to_nat(Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)))).
       exact Match. }
     rewrite Select in Equation. unfold NutProof.LoadRFWriteCompatibility.LoadRFWriteCompatibility.reference_selected in Equation. rewrite Aligned /= in Equation.
     case Reset:(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))).
     - split;first by move=>_.
       move=>_. apply(proj2 Equation).
       unfold NutProof.MisaRFWriteCompatibility.MisaRFWriteCompatibility.compatible. rewrite Reset.
       case:(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==to_nat(Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)));[reflexivity|exact Logic.I].
     - have Ref:=CheckerLDReferenceEffect.CheckerLDReferenceEffect.actual_next_lane after d Selected RMember.
       unfold CheckerLDReferenceEffect.CheckerLDReferenceEffect.update in Ref.
       rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal after)Reset in Ref.
       unfold NutProof.LoadSynchronizedLDLocalStep.LoadSynchronizedLDLocalStep.lane_relation. rewrite Ref. reflexivity. }
   split;first exact LaneEq.
   case Reset:(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))).
   + move=>p d DMember RMember Index.
     have Equation:=LaneEq p d DMember RMember Index. rewrite Reset in Equation.
     exact(proj2 Equation Logic.I).
   + split.
     * move=>Related p d DMember RMember Index.
       have Equation:=LaneEq p d DMember RMember Index. rewrite Reset in Equation.
       exact(proj1 Equation(Related p d DMember RMember Index)).
     * move=>Zero p d DMember RMember Index.
       have Equation:=LaneEq p d DMember RMember Index. rewrite Reset in Equation.
       exact(proj2 Equation(Zero p d DMember RMember Index)).
Qed.
Print Assumptions actual_rf_step.
End LoadLDConditionalLocalStep.
