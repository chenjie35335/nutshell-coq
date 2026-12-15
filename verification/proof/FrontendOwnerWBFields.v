From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FrontendOwnerEXFields PCPipelineObservation.
Module FrontendOwnerWBFields.





Theorem actual_fields choices initial whole current entry last origins items sources owners owner:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 exists id capture,owners owner=Some(id,capture) /\ DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id capture /\
 Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num capture).
Proof.
 move=>Flow. destruct Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources owners Past Link Eval].
 - discriminate.
 - have Formula:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=
    if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))&&
       is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))&&
       ~~is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))
    then EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)else None.
   { destruct Link. reflexivity. }
   rewrite Formula.
   case Gate:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))&&is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))&& ~~is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))));last discriminate.
   move=>Slot.
   have[id[capture[Source[Event[PC PNPC]]]]]:=FrontendOwnerEXFields.FrontendOwnerEXFields.actual_fields _ _ _ _ _ _ _ _ _ _ owner Past Slot.
   have History:=FrontendOwnerLiveSources.FrontendOwnerLiveSources.history _ _ _ _ _ _ _ _ _ _ Past.
   have[last_seen[_[Bound _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _ (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
   have Different:Nat.eqb owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)=false.
   { apply Nat.eqb_neq. rewrite Slot in Bound. move=>Same. subst owner. exact(Nat.lt_irrefl _ Bound). }
   have Consume:is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false.
   { move/andP:Gate=>[_ /negbTE Clear]. exact Clear. }
   have Next:Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=
      LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 7676%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
   { destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace]. exact(PCPipelineObservation.PCPipelineObservation.ex_pc_to_wb_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 Consume). }
   exists id,capture. split.
   + unfold FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.record. rewrite Different. case:(is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))));exact Source.
   + split;first exact Event. by rewrite Next PC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Print Assumptions actual_fields.
End FrontendOwnerWBFields.
