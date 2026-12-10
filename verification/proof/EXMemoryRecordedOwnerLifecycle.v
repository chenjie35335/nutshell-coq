From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryRetainedOwnerDeparture EXIssueSurvivalWindow EXIssueHistoryPrefix.
Module EXMemoryRecordedOwnerLifecycle.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module F:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module S:=EXIssueSurvivalWindow.EXIssueSurvivalWindow.
Module D:=EXMemoryRetainedOwnerDeparture.EXMemoryRetainedOwnerDeparture.
Definition seen_checker q choices initial whole owner(finish:P.point choices):Prop:=
 exists n point,PF.actual_execution q choices initial whole point /\
 P.ancestor q choices initial whole n point finish /\T.checker_token(P.tokens choices point)=Some owner.
Definition cancelled_at choices owner(p next:P.point choices):Prop:=
 (~S.present owner(P.tokens choices next) /\
 ((T.ex_token(P.tokens choices p)=Some owner /\
   (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices p)))=false \/
    is_zero(Store.acc 8381%num(A.lane_store(P.actual choices p)))=false \/
    is_zero(Store.acc 8320%num(A.lane_store(P.actual choices p)))=false)) \/
  (T.wb_token(P.tokens choices p)=Some owner /\is_zero(Store.acc 7922%num(A.lane_store(P.actual choices p)))=false))) \/
 (P.cycle choices p=owner /\is_zero(Store.acc 8324%num(A.lane_store(P.actual choices p)))=false /\
  (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices p)))=false \/
   is_zero(Store.acc 8381%num(A.lane_store(P.actual choices p)))=false)).
Definition cancelled q choices initial whole owner(finish:P.point choices):Prop:=
 exists n point next,P.link q choices initial whole point next /\
 P.ancestor q choices initial whole n next finish /\cancelled_at choices owner point next.
Lemma present_cases owner tokens:S.present owner tokens \/~S.present owner tokens.
Proof.
 case EX:(T.ex_token tokens==Some owner).
 - left;left;by move/eqP:EX.
 - case WB:(T.wb_token tokens==Some owner).
   + left;right;left;by move/eqP:WB.
   + case Checker:(T.checker_token tokens==Some owner).
     * left;right;right;by move/eqP:Checker.
     * right. move=>[Slot|[Slot|Slot]];[rewrite Slot eqxx in EX|rewrite Slot eqxx in WB|rewrite Slot eqxx in Checker];discriminate.
Qed.
Lemma seen_extend q choices initial whole owner p next:
 seen_checker q choices initial whole owner p ->P.link q choices initial whole p next ->seen_checker q choices initial whole owner next.
Proof.
 move=>[n[point[Actual[Chain Slot]]]]Link.
 exists(Nat.add n 1),point. split;first exact Actual. split;last exact Slot.
 apply(P.compose q choices initial whole n 1 point p next Chain).
 eapply P.earlier;first exact Link. apply P.here.
Qed.
Lemma cancelled_extend q choices initial whole owner p next:
 cancelled q choices initial whole owner p ->P.link q choices initial whole p next ->cancelled q choices initial whole owner next.
Proof.
 move=>[n[point[after[Link[Chain Cause]]]]]Last.
 exists(Nat.add n 1),point,after. split;first exact Link. split;last exact Cause.
 apply(P.compose q choices initial whole n 1 after p next Chain).
 eapply P.earlier;first exact Last. apply P.here.
Qed.
Lemma actual_present_departure q choices initial whole p next owner:
 P.link q choices initial whole p next ->S.present owner(P.tokens choices p) ->
 T.checker_token(P.tokens choices p)<>Some owner ->~S.present owner(P.tokens choices next) ->
 cancelled_at choices owner p next.
Proof.
 move=>Link Present NotChecker Gone. have Saved:=Link.
 destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 E Prefix History].
 destruct Present as[EX|[WB|Checker]];last contradiction NotChecker.
 - have Trace:=F.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
   have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
   have Cache:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
   have Queue:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue _ _ _ _ _ _ _ _ _ Cache.
   have Joint:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint _ _ _ _ _ _ _ _ Queue.
   have[Same|[Changed Cause]]:=D.actual_owner_step choices k s0 tokens stores entry older i0 v0 owner Joint EX.
   + exfalso;apply Gone;left;exact Same.
   + left. split;first exact Gone. left. split;first exact EX.
     destruct Cause as[Reset|[Flush|Consume]].
     * left;exact Reset.
     * right;left;exact Flush.
     * case Reset:(is_zero(Store.acc 1297%num(A.lane_store v0)));last by left.
       case Flush:(is_zero(Store.acc 8320%num(A.lane_store v0)));last by right;right.
       exfalso;apply Gone;right;left.
       by cbn[P.tokens P.point_of T.advance_tokens T.wb_token];rewrite Reset Flush Consume EX.
 - left. split;first exact Gone. right. split;first exact WB.
   case Reset:(is_zero(Store.acc 7922%num(A.lane_store v0)));last reflexivity.
   exfalso;apply Gone;right;right.
   by cbn[P.tokens P.point_of T.advance_tokens T.checker_token];rewrite Reset WB.
Qed.
Theorem recorded_owner_present_seen_or_cancelled q choices initial whole k older inputs states
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states)tokens stores entry labels cache query output:
 F.execution q choices initial whole k older inputs states view tokens stores entry labels cache query output ->
 forall owner issue,stores owner=Some issue ->
 S.present owner tokens \/seen_checker q choices initial whole owner(P.point_of view tokens stores entry labels cache query output) \/
 cancelled q choices initial whole owner(P.point_of view tokens stores entry labels cache query output).
Proof.
 move=>E. induction E as
 [initial_inputs inputs states view First Prefix History |
 k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 E IH Prefix History];move=>owner issue At.
 - discriminate At.
 - have Link:=P.link_next q choices initial whole k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 E Prefix History.
   have Actual:=PF.link_left_execution _ _ _ _ _ _ Link.
   pose nextpoint:=P.point_of v1(T.advance_tokens k(A.lane_store v0)tokens)
   (H.record_issue k(A.lane_store v0)stores)(J.advance k(A.lane_store v0)tokens entry)
   (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(V.view_state v1))(J.advance k(A.lane_store v0)tokens entry)labels)
   (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(V.view_state v0)tokens cache)
   (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(V.view_state v0)tokens query)
   (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(V.view_state v0)query output).
   destruct(Nat.eq_dec owner k)as[Fresh|Old].
   + subst owner.
     have Trace:=F.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
     have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
     have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
     have Issue:is_zero(Store.acc 8324%num(A.lane_store v0))=false.
     { unfold H.record_issue in At. case Issue:(is_zero(Store.acc 8324%num(A.lane_store v0)))in At;last exact Issue.
       have Age:=EXIssueHistoryPrefix.EXIssueHistoryPrefix.recorded_before choices k s0 tokens stores Origin k issue At. lia. }
     case Reset:(is_zero(Store.acc 1297%num(A.lane_store v0))).
     * case Flush:(is_zero(Store.acc 8381%num(A.lane_store v0))).
       -- left;left. by cbn[T.advance_tokens T.ex_token];rewrite Reset Flush Issue.
       -- right;right. exists 0,(P.point_of v0 tokens stores entry labels cache query output),nextpoint.
          split;first exact Link. split;first apply P.here. right.
          split;first reflexivity. split;first exact Issue. right;exact Flush.
     * right;right. exists 0,(P.point_of v0 tokens stores entry labels cache query output),nextpoint.
       split;first exact Link. split;first apply P.here. right.
       split;first reflexivity. split;first exact Issue. left;exact Reset.
   + have OldAt:stores owner=Some issue.
     { unfold H.record_issue in At. case Issue:(is_zero(Store.acc 8324%num(A.lane_store v0)))in At;first exact At.
       have Different:Nat.eqb owner k=false by apply Nat.eqb_neq.
       rewrite Different in At. exact At. }
     destruct(IH owner issue OldAt)as[Present|[Seen|Cancelled]].
     * have[Still|Gone]:=present_cases owner(T.advance_tokens k(A.lane_store v0)tokens);first by left.
       case Checker:(T.checker_token tokens==Some owner).
       -- move/eqP:Checker=>Checker. right;left.
          exists 1,(P.point_of v0 tokens stores entry labels cache query output).
          split;first exact Actual. split;last exact Checker.
          eapply P.earlier;first exact Link. apply P.here.
       -- have NotChecker:T.checker_token tokens<>Some owner by move=>Same;rewrite Same eqxx in Checker;discriminate.
          right;right. exists 0,(P.point_of v0 tokens stores entry labels cache query output),nextpoint.
          split;first exact Link. split;first apply P.here.
          exact(actual_present_departure q choices initial whole _ _ owner Link Present NotChecker Gone).
     * right;left;exact(seen_extend q choices initial whole owner _ _ Seen Link).
     * right;right;exact(cancelled_extend q choices initial whole owner _ _ Cancelled Link).
Qed.
Corollary recorded_departed_owner_seen_or_cancelled q choices initial whole k older inputs states
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states)tokens stores entry labels cache query output owner issue:
 F.execution q choices initial whole k older inputs states view tokens stores entry labels cache query output ->
 stores owner=Some issue ->~S.present owner tokens ->
 seen_checker q choices initial whole owner(P.point_of view tokens stores entry labels cache query output) \/
 cancelled q choices initial whole owner(P.point_of view tokens stores entry labels cache query output).
Proof.
 move=>E At Gone. destruct(recorded_owner_present_seen_or_cancelled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E owner issue At)as[Present|Cases];last exact Cases.
 contradiction Gone.
Qed.
Print Assumptions actual_present_departure.
Print Assumptions recorded_owner_present_seen_or_cancelled.
Print Assumptions recorded_departed_owner_seen_or_cancelled.
End EXMemoryRecordedOwnerLifecycle.
