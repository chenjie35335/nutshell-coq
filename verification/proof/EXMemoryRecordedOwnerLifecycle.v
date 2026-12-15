From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryRetainedOwnerDeparture EXIssueSurvivalWindow EXIssueHistoryPrefix.
Module EXMemoryRecordedOwnerLifecycle.










Definition seen_checker q choices initial whole owner(finish:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 exists n point,NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution q choices initial whole point /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole n point finish /\NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices point)=Some owner.
Definition cancelled_at choices owner(p next:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 (~NutProof.EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices next) /\
 ((NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices p)=Some owner /\
   (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p)))=false \/
    is_zero(Store.acc 8381%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p)))=false \/
    is_zero(Store.acc 8320%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p)))=false)) \/
  (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices p)=Some owner /\is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p)))=false))) \/
 (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices p=owner /\is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p)))=false /\
  (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p)))=false \/
   is_zero(Store.acc 8381%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p)))=false)).
Definition cancelled q choices initial whole owner(finish:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 exists n point next,NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole point next /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole n next finish /\cancelled_at choices owner point next.
Lemma present_cases owner tokens:NutProof.EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner tokens \/~NutProof.EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner tokens.
Proof.
 case EX:(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens==Some owner).
 - left;left;by move/eqP:EX.
 - case WB:(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens==Some owner).
   + left;right;left;by move/eqP:WB.
   + case Checker:(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens==Some owner).
     * left;right;right;by move/eqP:Checker.
     * right. move=>[Slot|[Slot|Slot]];[rewrite Slot eqxx in EX|rewrite Slot eqxx in WB|rewrite Slot eqxx in Checker];discriminate.
Qed.
Lemma seen_extend q choices initial whole owner p next:
 seen_checker q choices initial whole owner p ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole p next ->seen_checker q choices initial whole owner next.
Proof.
 move=>[n[point[Actual[Chain Slot]]]]Link.
 exists(Nat.add n 1),point. split;first exact Actual. split;last exact Slot.
 apply(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.compose q choices initial whole n 1 point p next Chain).
 eapply NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.earlier;first exact Link. apply NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here.
Qed.
Lemma cancelled_extend q choices initial whole owner p next:
 cancelled q choices initial whole owner p ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole p next ->cancelled q choices initial whole owner next.
Proof.
 move=>[n[point[after[Link[Chain Cause]]]]]Last.
 exists(Nat.add n 1),point,after. split;first exact Link. split;last exact Cause.
 apply(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.compose q choices initial whole n 1 after p next Chain).
 eapply NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.earlier;first exact Last. apply NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here.
Qed.
Lemma actual_present_departure q choices initial whole p next owner:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole p next ->NutProof.EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices p) ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices p)<>Some owner ->~NutProof.EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices next) ->
 cancelled_at choices owner p next.
Proof.
 move=>Link Present NotChecker Gone. have Saved:=Link.
 destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 E Prefix History].
 destruct Present as[EX|[WB|Checker]];last contradiction NotChecker.
 - have Trace:=NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
   have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
   have Cache:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
   have Queue:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue _ _ _ _ _ _ _ _ _ Cache.
   have Joint:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint _ _ _ _ _ _ _ _ Queue.
   have[Same|[Changed Cause]]:=NutProof.EXMemoryRetainedOwnerDeparture.EXMemoryRetainedOwnerDeparture.actual_owner_step choices k s0 tokens stores entry older i0 v0 owner Joint EX.
   + exfalso;apply Gone;left;exact Same.
   + left. split;first exact Gone. left. split;first exact EX.
     destruct Cause as[Reset|[Flush|Consume]].
     * left;exact Reset.
     * right;left;exact Flush.
     * case Reset:(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));last by left.
       case Flush:(is_zero(Store.acc 8320%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));last by right;right.
       exfalso;apply Gone;right;left.
       by cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token];rewrite Reset Flush Consume EX.
 - left. split;first exact Gone. right. split;first exact WB.
   case Reset:(is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));last reflexivity.
   exfalso;apply Gone;right;right.
   by cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token];rewrite Reset WB.
Qed.
Theorem recorded_owner_present_seen_or_cancelled q choices initial whole k older inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states)tokens stores entry labels cache query output:
 NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k older inputs states view tokens stores entry labels cache query output ->
 forall owner issue,stores owner=Some issue ->
 NutProof.EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner tokens \/seen_checker q choices initial whole owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output) \/
 cancelled q choices initial whole owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output).
Proof.
 move=>E. induction E as
 [initial_inputs inputs states view First Prefix History |
 k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 E IH Prefix History];move=>owner issue At.
 - discriminate At.
 - have Link:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link_next q choices initial whole k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 E Prefix History.
   have Actual:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_left_execution _ _ _ _ _ _ Link.
   pose nextpoint:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of v1(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)
   (NutProof.EXFunctionHistory.EXFunctionHistory.record_issue k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)
   (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)labels)
   (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens cache)
   (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens query)
   (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)query output).
   destruct(Nat.eq_dec owner k)as[Fresh|Old].
   + subst owner.
     have Trace:=NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
     have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
     have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
     have Issue:is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))=false.
     { unfold NutProof.EXFunctionHistory.EXFunctionHistory.record_issue in At. case Issue:(is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)))in At;last exact Issue.
       have Age:=EXIssueHistoryPrefix.EXIssueHistoryPrefix.recorded_before choices k s0 tokens stores Origin k issue At. lia. }
     case Reset:(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
     * case Flush:(is_zero(Store.acc 8381%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
       -- left;left. by cbn[NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token];rewrite Reset Flush Issue.
       -- right;right. exists 0,(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of v0 tokens stores entry labels cache query output),nextpoint.
          split;first exact Link. split;first apply NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here. right.
          split;first reflexivity. split;first exact Issue. right;exact Flush.
     * right;right. exists 0,(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of v0 tokens stores entry labels cache query output),nextpoint.
       split;first exact Link. split;first apply NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here. right.
       split;first reflexivity. split;first exact Issue. left;exact Reset.
   + have OldAt:stores owner=Some issue.
     { unfold NutProof.EXFunctionHistory.EXFunctionHistory.record_issue in At. case Issue:(is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)))in At;first exact At.
       have Different:Nat.eqb owner k=false by apply Nat.eqb_neq.
       rewrite Different in At. exact At. }
     destruct(IH owner issue OldAt)as[Present|[Seen|Cancelled]].
     * have[Still|Gone]:=present_cases owner(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens);first by left.
       case Checker:(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens==Some owner).
       -- move/eqP:Checker=>Checker. right;left.
          exists 1,(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of v0 tokens stores entry labels cache query output).
          split;first exact Actual. split;last exact Checker.
          eapply NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.earlier;first exact Link. apply NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here.
       -- have NotChecker:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens<>Some owner by move=>Same;rewrite Same eqxx in Checker;discriminate.
          right;right. exists 0,(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of v0 tokens stores entry labels cache query output),nextpoint.
          split;first exact Link. split;first apply NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here.
          exact(actual_present_departure q choices initial whole _ _ owner Link Present NotChecker Gone).
     * right;left;exact(seen_extend q choices initial whole owner _ _ Seen Link).
     * right;right;exact(cancelled_extend q choices initial whole owner _ _ Cancelled Link).
Qed.
Corollary recorded_departed_owner_seen_or_cancelled q choices initial whole k older inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states)tokens stores entry labels cache query output owner issue:
 NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k older inputs states view tokens stores entry labels cache query output ->
 stores owner=Some issue ->~NutProof.EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner tokens ->
 seen_checker q choices initial whole owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output) \/
 cancelled q choices initial whole owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output).
Proof.
 move=>E At Gone. destruct(recorded_owner_present_seen_or_cancelled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E owner issue At)as[Present|Cases];last exact Cases.
 contradiction Gone.
Qed.
Print Assumptions actual_present_departure.
Print Assumptions recorded_owner_present_seen_or_cancelled.
Print Assumptions recorded_departed_owner_seen_or_cancelled.
End EXMemoryRecordedOwnerLifecycle.
