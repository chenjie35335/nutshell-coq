From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require LoadSynchronizedLDRFDataStep LoadSynchronizedLDWriteSelection RFPhaseBitwiseWritebackStep CheckerLDReferenceEffect ReferenceLDDestination.
Module LoadSynchronizedLDLocalStep.

















Definition store {choices}(point:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point).
Definition tracked_zero(state:firrtl.LoCircuit.LoCircuit.module_state):Prop:=
 forall p d,List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->List.In d NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p=NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d) ->
 Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(firrtl.LoCircuit.LoCircuit.current_values state)=zeros 64.
Definition lane_relation(state:firrtl.LoCircuit.LoCircuit.module_state)p d:Prop:=
 Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(firrtl.LoCircuit.LoCircuit.current_values state)=
 Store.acc(NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(firrtl.LoCircuit.LoCircuit.next_registers state).
Definition normal_result {choices phase previous inputs states}(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):Prop:=
 (forall p d,List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->List.In d NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p=NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d) ->
  (lane_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)p d <->
   if is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))then True else Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=zeros 64)) /\
 (if is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))then NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)
  else(NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)<->tracked_zero(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

Theorem actual_rf_cases choices inputs initial current captured value tail next_inputs next_states
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs next_states)
 events owner:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)1[::lo_module_0]0%num[::]
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs false=Some next_states ->
 is_zero(Store.acc 28347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(store current))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))) ->
 NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 (exists before response steps,
  NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response /\
  NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current /\
  (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)<>Some owner \/is_zero(Store.acc 8256%num(store before))=false)) \/
 normal_result after.
Proof.
 move=>Initialize Along Execution Ledger Evaluate Selected IH Token WB.
 have[db[dr[dn[DBorn[DPath DataCases]]]]]:=LoadSynchronizedLDRFDataStep.LoadSynchronizedLDRFDataStep.actual_rf_data_step
  choices inputs initial current captured value tail next_inputs next_states after events owner
  Initialize Along Execution Ledger Evaluate Selected IH Token WB.
 destruct DataCases as[Departed|[Previous|[DData[RData Lanes]]]].
 - left. exists db,dr,dn. exact(conj DBorn(conj DPath(or_introl Departed))).
 - left. exists db,dr,dn. exact(conj DBorn(conj DPath(or_intror Previous))).
 - have[cb[cr[cn[CBorn[CPath ControlCases]]]]]:=LoadSynchronizedLDWriteSelection.LoadSynchronizedLDWriteSelection.actual_head_write_selection
    choices inputs initial current captured value tail next_inputs next_states after events owner
    Initialize Along Execution Ledger Evaluate Selected Token WB.
   destruct ControlCases as[Departed|[Previous|[WEN RD]]].
   + left. exists cb,cr,cn. exact(conj CBorn(conj CPath(or_introl Departed))).
   + left. exists cb,cr,cn. exact(conj CBorn(conj CPath(or_intror Previous))).
   + right.
     have Width:size(Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))= 5.
     { by rewrite(ReferenceLDDestination.ReferenceLDDestination.actual_field after Selected)size_extract. }
     have LaneEq:forall p d,List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->List.In d NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p=NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d) ->
      (lane_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)p d <->
       if is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))then True else Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=zeros 64).
     { move=>p d DMember RMember Index.
       have Equation:=Lanes p d DMember RMember Index.
       have Match:=RFPhaseBitwiseWritebackStep.RFPhaseBitwiseWritebackStep.destination_match
        (Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p)Width
        (RFPhaseBitwiseWritebackStep.RFPhaseBitwiseWritebackStep.lane_bound p DMember).
       have Select:NutProof.LoadRFWriteCompatibility.LoadRFWriteCompatibility.dut_selected p(store current)=(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==to_nat(Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))).
       { unfold NutProof.LoadRFWriteCompatibility.LoadRFWriteCompatibility.dut_selected. rewrite WEN RD.
         change((Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)==from_nat 5(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p))=(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==to_nat(Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)))).
         exact Match. }
       rewrite Select in Equation.
       case Reset:(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))).
       - split;first by move=>_.
         move=>_. apply(proj2 Equation).
         unfold NutProof.MisaRFWriteCompatibility.MisaRFWriteCompatibility.compatible. rewrite Reset.
         case:(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==to_nat(Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)));[reflexivity|exact Logic.I].
       - have Ref:=CheckerLDReferenceEffect.CheckerLDReferenceEffect.actual_next_lane after d Selected RMember.
         unfold CheckerLDReferenceEffect.CheckerLDReferenceEffect.update in Ref.
         rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal after)Reset in Ref.
         unfold lane_relation. rewrite Ref. reflexivity. }
     split;first exact LaneEq.
     case Reset:(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))).
     * move=>p d DMember RMember Index.
       have Equation:=LaneEq p d DMember RMember Index. rewrite Reset in Equation.
       exact(proj2 Equation Logic.I).
     * split.
       -- move=>Related p d DMember RMember Index.
          have Equation:=LaneEq p d DMember RMember Index. rewrite Reset in Equation.
          exact(proj1 Equation(Related p d DMember RMember Index)).
       -- move=>Zero p d DMember RMember Index.
          have Equation:=LaneEq p d DMember RMember Index. rewrite Reset in Equation.
          exact(proj2 Equation(Zero p d DMember RMember Index)).
Qed.
Print Assumptions actual_rf_cases.
End LoadSynchronizedLDLocalStep.
