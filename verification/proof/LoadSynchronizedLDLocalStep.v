From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require LoadSynchronizedLDRFDataStep LoadSynchronizedLDWriteSelection RFPhaseBitwiseWritebackStep CheckerLDReferenceEffect ReferenceLDDestination.
Module LoadSynchronizedLDLocalStep.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module L:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module DM:=DUTRFSharedMetadata.DUTRFSharedMetadata.
Module RM:=ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.
Module RB:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.
Module Comp:=LoadRFWriteCompatibility.LoadRFWriteCompatibility.
Module Math:=MisaRFWriteCompatibility.MisaRFWriteCompatibility.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Definition store {choices}(point:P.point choices):=A.lane_store(P.actual choices point).
Definition tracked_zero(state:C.module_state):Prop:=
 forall p d,List.In p DM.lanes ->List.In d RB.lanes ->L.rf_index p=RM.lane_index(RB.lane_reference d) ->
 Store.acc(L.rf_register p)(C.current_values state)=zeros 64.
Definition lane_relation(state:C.module_state)p d:Prop:=
 Store.acc(L.rf_register p)(C.current_values state)=
 Store.acc(RM.current_register(RB.lane_reference d))(C.next_registers state).
Definition normal_result {choices phase previous inputs states}(after:V.edge_view choices phase previous inputs states):Prop:=
 (forall p d,List.In p DM.lanes ->List.In d RB.lanes ->L.rf_index p=RM.lane_index(RB.lane_reference d) ->
  (lane_relation(V.view_state after)p d <->
   if is_zero(Store.acc 1297%num(A.lane_store after))then True else Store.acc(L.rf_register p)(A.lane_store after)=zeros 64)) /\
 (if is_zero(Store.acc 1297%num(A.lane_store after))then RF.state_relation(V.view_state after)
  else(RF.state_relation(V.view_state after)<->tracked_zero(V.view_state after))).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

Theorem actual_rf_cases choices inputs initial current captured value tail next_inputs next_states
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
 (is_zero(Store.acc 1297%num(store current))=true ->RF.state_relation(V.view_state(P.actual choices current))) ->
 J.capture_token captured=Some owner ->T.wb_token(P.tokens choices current)=Some owner ->
 (exists before response steps,
  P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response /\
  P.ancestor Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current /\
  (T.ex_token(P.tokens choices response)<>Some owner \/is_zero(Store.acc 8256%num(store before))=false)) \/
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
     have Width:size(Store.acc 15936%num(A.lane_store after))= 5.
     { by rewrite(ReferenceLDDestination.ReferenceLDDestination.actual_field after Selected)size_extract. }
     have LaneEq:forall p d,List.In p DM.lanes ->List.In d RB.lanes ->L.rf_index p=RM.lane_index(RB.lane_reference d) ->
      (lane_relation(V.view_state after)p d <->
       if is_zero(Store.acc 1297%num(A.lane_store after))then True else Store.acc(L.rf_register p)(A.lane_store after)=zeros 64).
     { move=>p d DMember RMember Index.
       have Equation:=Lanes p d DMember RMember Index.
       have Match:=RFPhaseBitwiseWritebackStep.RFPhaseBitwiseWritebackStep.destination_match
        (Store.acc 15936%num(A.lane_store after))(L.rf_index p)Width
        (RFPhaseBitwiseWritebackStep.RFPhaseBitwiseWritebackStep.lane_bound p DMember).
       have Select:Comp.dut_selected p(store current)=(L.rf_index p==to_nat(Store.acc 15936%num(A.lane_store after))).
       { unfold Comp.dut_selected. rewrite WEN RD.
         change((Store.acc 15936%num(A.lane_store after)==from_nat 5(L.rf_index p))=(L.rf_index p==to_nat(Store.acc 15936%num(A.lane_store after)))).
         exact Match. }
       rewrite Select in Equation.
       case Reset:(is_zero(Store.acc 1297%num(A.lane_store after))).
       - split;first by move=>_.
         move=>_. apply(proj2 Equation).
         unfold Math.compatible. rewrite Reset.
         case:(L.rf_index p==to_nat(Store.acc 15936%num(A.lane_store after)));[reflexivity|exact Logic.I].
       - have Ref:=CheckerLDReferenceEffect.CheckerLDReferenceEffect.actual_next_lane after d Selected RMember.
         unfold CheckerLDReferenceEffect.CheckerLDReferenceEffect.update in Ref.
         rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal after)Reset in Ref.
         unfold lane_relation. rewrite Ref. reflexivity. }
     split;first exact LaneEq.
     case Reset:(is_zero(Store.acc 1297%num(A.lane_store after))).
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
