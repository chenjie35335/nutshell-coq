From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require LoadSynchronizedLDHeadData LoadLDReferenceAlignedData LoadRFWriteCompatibility.
Module LoadSynchronizedLDRFDataStep.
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
Module Comp:=LoadRFWriteCompatibility.LoadRFWriteCompatibility.
Module Math:=MisaRFWriteCompatibility.MisaRFWriteCompatibility.
Module DM:=DUTRFSharedMetadata.DUTRFSharedMetadata.
Module RM:=ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.
Module RB:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.
Module Shape:=ReferenceLDDataShape.ReferenceLDDataShape.
Definition store {choices}(point:P.point choices):=A.lane_store(P.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

(* The normal data path is proved, not assumed. The residual RF criterion
   contains only actual write selections, reset and the old lane value. *)
Theorem actual_rf_data_step choices inputs initial current captured value tail next_inputs next_states
 (after:V.edge_view choices(F.Cycle(P.cycle choices current).+1)(P.states choices current)next_inputs next_states)
 events owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)events ->
 R.eval_module choices(F.Cycle(P.cycle choices current).+1)1[::lo_module_0]0%num[::]
  (P.states choices current)next_inputs false=Some next_states ->
 is_zero(Store.acc 28347%num(A.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(store current))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state(P.actual choices current))) ->
 J.capture_token captured=Some owner ->T.wb_token(P.tokens choices current)=Some owner ->
 exists before response steps,
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response /\
 P.ancestor Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current /\
 (T.ex_token(P.tokens choices response)<>Some owner \/
  is_zero(Store.acc 8256%num(store before))=false \/
  (Store.acc 8025%num(store current)=value /\Store.acc 28499%num(A.lane_store after)=value /\
   forall p d,List.In p DM.lanes ->List.In d RB.lanes ->L.rf_index p=RM.lane_index(RB.lane_reference d) ->
   (Store.acc(L.rf_register p)(A.lane_store after)=Store.acc(RM.current_register(RB.lane_reference d))(C.next_registers(V.view_state after)) <->
    Math.compatible(Store.acc(L.rf_register p)(store current))value value
     (Comp.dut_selected p(store current))(L.rf_index p==to_nat(Store.acc 15936%num(A.lane_store after)))
     (is_zero(Store.acc 1297%num(A.lane_store after)))))).
Proof.
 move=>Initialize Along Execution Ledger Evaluate Selected IH Token WB.
 have DataHistory:=S.data_history choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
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
  Ledger Initialize Along DataHistory DataTrace Evaluate Selected IH Token WB.
 have[before[response[steps[Born[Path[Entry[Payload Cases]]]]]]]:=LoadSynchronizedLDHeadData.LoadSynchronizedLDHeadData.actual_ld_head_data
  choices inputs initial current captured value tail next_inputs next_states after events owner
  Initialize Along Execution Ledger Evaluate Selected Token WB.
 exists before,response,steps. split;first exact Born. split;first exact Path.
 destruct Cases as[Departed|[Previous|Data]].
 - left. exact Departed.
 - right;left. exact Previous.
 - right;right. split;first exact Data. split;first exact RefData.
   have Widths:=H.actual_widths choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)
    (P.entry choices current)((Some captured,value)::tail)DataHistory.
   have Width:=List.Forall_inv Widths. change(size value=64)in Width.
   have Low:low 64 value=value by rewrite -{1}Width low_size.
   move=>p d DMember RMember Index.
   have Equation:=Comp.actual_lane_iff choices(P.cycle choices current)(P.previous choices current)(P.inputs choices current)
    (P.states choices current)next_inputs next_states(P.tokens choices current)(P.stores choices current)events Ledger
    (P.actual choices current)after p d Evaluate Selected IH DMember RMember Index.
   unfold Comp.lane_criterion in Equation.
   rewrite -(Shape.actual_leaf after)Data RefData L.fit_uint_low !Low in Equation.
   unfold Comp.reference_selected in Equation. rewrite Aligned /= in Equation.
   exact Equation.
Qed.
Print Assumptions actual_rf_data_step.
End LoadSynchronizedLDRFDataStep.
