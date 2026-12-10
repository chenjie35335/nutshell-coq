From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require LoadLDConditionalEffects LoadLDReferenceAlignedData LoadSynchronizedLDLocalStep.
Module LoadLDConditionalLocalStep.
Module E:=LoadLDConditionalEffects.LoadLDConditionalEffects.
Module N:=LoadLDConditionalNormalCompletion.LoadLDConditionalNormalCompletion.
Module Old:=LoadSynchronizedLDLocalStep.LoadSynchronizedLDLocalStep.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module H:=LoadDataReceiptHistory.LoadDataReceiptHistory.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module L:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module DM:=DUTRFSharedMetadata.DUTRFSharedMetadata.
Module RM:=ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.
Module RB:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.
Module Comp:=LoadRFWriteCompatibility.LoadRFWriteCompatibility.
Module Math:=MisaRFWriteCompatibility.MisaRFWriteCompatibility.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Module Shape:=ReferenceLDDataShape.ReferenceLDDataShape.
Definition store {choices}(point:P.point choices):=A.lane_store(P.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

(* Reset-aware whole RF closure under the causally localized trap boundary.
   The shared RF relation is used only as the prefix induction hypothesis. *)
Theorem actual_rf_step choices inputs initial current captured value tail next_inputs next_states
 (after:V.edge_view choices(F.Cycle(P.cycle choices current).+1)(P.states choices current)next_inputs next_states)events owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)events ->
 R.eval_module choices(F.Cycle(P.cycle choices current).+1)1[::lo_module_0]0%num[::](P.states choices current)next_inputs false=Some next_states ->
 is_zero(Store.acc 28347%num(A.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(store current))=true ->RF.state_relation(V.view_state(P.actual choices current))) ->
 J.capture_token captured=Some owner ->T.wb_token(P.tokens choices current)=Some owner ->
 N.head_overlap_trap_clear choices inputs initial current captured owner ->Old.normal_result after.
Proof.
 move=>Initialize Along Execution Ledger Evaluate Selected IH Token WB Guard.
 have[Data[WEN RD]]:=E.actual_effects choices inputs initial current captured value tail next_inputs next_states after events owner
  Initialize Along Execution Ledger Evaluate Selected Token WB Guard.
   have History:=S.data_history choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
   have CurrentExecution:=S.actual_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
   have Trace:=EF.projects_trace Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
    (P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.actual choices current)
    (P.tokens choices current)(P.stores choices current)(P.entry choices current)(P.labels choices current)(P.cache choices current)(P.query choices current)(P.output choices current)CurrentExecution.
   have Erased:=S.erased_labels choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
   have DataTrace:EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history Q.LoadQueue choices initial
    (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(P.cycle choices current)(P.states choices current)
    (P.tokens choices current)(P.stores choices current)(P.entry choices current)(H.erase((Some captured,value)::tail))
    (P.cache choices current)(P.query choices current)(P.output choices current).
   { rewrite Erased. exact Trace. }
   have[Aligned[Read[Address RefData]]]:=LoadLDReferenceAlignedData.LoadLDReferenceAlignedData.actual_head_reference_data
    choices inputs initial(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)next_inputs next_states
    (P.actual choices current)after(P.tokens choices current)(P.stores choices current)events(P.entry choices current)captured value tail
    (P.cache choices current)(P.query choices current)(P.output choices current)owner
    Ledger Initialize Along History DataTrace Evaluate Selected IH Token WB.
   have Widths:=H.actual_widths choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)
    (P.entry choices current)((Some captured,value)::tail)History.
   have ValueWidth:=List.Forall_inv Widths. change(size value=64)in ValueWidth.
   have Low:low 64 value=value by rewrite -{1}ValueWidth low_size.
   have RDWidth:size(Store.acc 15936%num(A.lane_store after))= 5.
   { by rewrite(ReferenceLDDestination.ReferenceLDDestination.actual_field after Selected)size_extract. }
   have LaneEq:forall p d,List.In p DM.lanes ->List.In d RB.lanes ->L.rf_index p=RM.lane_index(RB.lane_reference d) ->
    (Old.lane_relation(V.view_state after)p d <->
     if is_zero(Store.acc 1297%num(A.lane_store after))then True else Store.acc(L.rf_register p)(A.lane_store after)=zeros 64).
   { move=>p d DMember RMember Index.
     have Equation:=Comp.actual_lane_iff choices(P.cycle choices current)(P.previous choices current)(P.inputs choices current)
      (P.states choices current)next_inputs next_states(P.tokens choices current)(P.stores choices current)events Ledger
      (P.actual choices current)after p d Evaluate Selected IH DMember RMember Index.
     unfold Comp.lane_criterion in Equation.
     rewrite -(Shape.actual_leaf after)Data RefData L.fit_uint_low !Low in Equation.
     have Match:=RFPhaseBitwiseWritebackStep.RFPhaseBitwiseWritebackStep.destination_match
      (Store.acc 15936%num(A.lane_store after))(L.rf_index p)RDWidth
      (RFPhaseBitwiseWritebackStep.RFPhaseBitwiseWritebackStep.lane_bound p DMember).
     have Select:Comp.dut_selected p(store current)=(L.rf_index p==to_nat(Store.acc 15936%num(A.lane_store after))).
     { unfold Comp.dut_selected. rewrite WEN RD.
       change((Store.acc 15936%num(A.lane_store after)==from_nat 5(L.rf_index p))=(L.rf_index p==to_nat(Store.acc 15936%num(A.lane_store after)))).
       exact Match. }
     rewrite Select in Equation. unfold Comp.reference_selected in Equation. rewrite Aligned /= in Equation.
     case Reset:(is_zero(Store.acc 1297%num(A.lane_store after))).
     - split;first by move=>_.
       move=>_. apply(proj2 Equation).
       unfold Math.compatible. rewrite Reset.
       case:(L.rf_index p==to_nat(Store.acc 15936%num(A.lane_store after)));[reflexivity|exact Logic.I].
     - have Ref:=CheckerLDReferenceEffect.CheckerLDReferenceEffect.actual_next_lane after d Selected RMember.
       unfold CheckerLDReferenceEffect.CheckerLDReferenceEffect.update in Ref.
       rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal after)Reset in Ref.
       unfold Old.lane_relation. rewrite Ref. reflexivity. }
   split;first exact LaneEq.
   case Reset:(is_zero(Store.acc 1297%num(A.lane_store after))).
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
