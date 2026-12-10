From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportExecutionAncestorFacts EXMemoryNormalPendingOwnerMinimalFacts EXMemoryReportJointWitness DUTIssueCaptureProgress.
Module EXMemoryRetainedOwnerDeparture.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module F:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module W:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Definition loss_cause(store:Store.t):Prop:=
 is_zero(Store.acc 1297%num store)=false \/is_zero(Store.acc 8381%num store)=false \/
 is_zero(Store.acc 8256%num store)=false.
Definition departure q choices initial whole(e:J.capture)id(finish:P.point choices):Prop:=
 exists n loss next,
 P.link q choices initial whole loss next /\ P.ancestor q choices initial whole n next finish /\
 J.capture_cycle e<=P.cycle choices loss /\
 T.ex_token(P.tokens choices loss)=Some id /\
 T.ex_token(P.tokens choices next)<>Some id /\
 loss_cause(A.lane_store(P.actual choices loss)) /\
 (P.entry choices loss=Some e \/
 J.advance(P.cycle choices loss)(A.lane_store(P.actual choices loss))(P.tokens choices loss)(P.entry choices loss)=Some e).
(* A fresh issue cannot silently replace a live owner: actual issue capture
   with occupied EX implies EX consume. Reset/flush/consume stay distinct. *)
Lemma actual_owner_step choices k states tokens stores entry previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)id:
 J.history choices k states tokens stores entry ->T.ex_token tokens=Some id ->
 T.ex_token(T.advance_tokens k(A.lane_store view)tokens)=Some id \/
 (T.ex_token(T.advance_tokens k(A.lane_store view)tokens)<>Some id /\loss_cause(A.lane_store view)).
Proof.
 move=>History Slot.
 have Origin:=J.projects_same_origin _ _ _ _ _ _ History.
 have Valid:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens
 (W.source_tokens _ _ _ _ _ Origin)(V.view_state view)(V.view_root view).
 have Live:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.slot_live view tokens id Valid Slot.
 have Cause:T.ex_token(T.advance_tokens k(A.lane_store view)tokens)=Some id \/loss_cause(A.lane_store view).
 { case Reset:(is_zero(Store.acc 1297%num(A.lane_store view)));last by right;left.
   case Flush:(is_zero(Store.acc 8381%num(A.lane_store view)));last by right;right;left.
   case Consume:(is_zero(Store.acc 8256%num(A.lane_store view)));last by right;right;right.
   case Issue:(is_zero(Store.acc 8324%num(A.lane_store view))).
   - left. by cbn[T.advance_tokens T.ex_token];rewrite Reset Flush Issue Consume Slot.
   - have LiveZero:is_zero(Store.acc 8009%num(A.lane_store view))=false by rewrite Live.
     have Progress:=DUTIssueCaptureProgress.ICP.issue_capture_with_live_ex_advances_wb choices _ _ _ _ view Issue LiveZero.
     rewrite Consume in Progress. discriminate Progress. }
 destruct Cause as[Same|Cause];first by left.
 case Next:(T.ex_token(T.advance_tokens k(A.lane_store view)tokens))=>[nextid|].
 - destruct(Nat.eq_dec nextid id)as[Same|Different].
   + subst nextid. left;reflexivity.
   + right. split;last exact Cause. move=>Equal. injection Equal as Same. exact(Different Same).
 - right. split;last exact Cause. discriminate.
Qed.
Lemma departure_extend q choices initial whole e id p next:
 departure q choices initial whole e id p ->P.link q choices initial whole p next ->
 departure q choices initial whole e id next.
Proof.
 move=>[n[loss[after[Link[Chain[Age[Slot[Gone[Cause Entry]]]]]]]]]Last.
 exists(Nat.add n 1),loss,after. split;first exact Link. split.
 - apply(P.compose q choices initial whole n 1 after p next Chain).
   eapply P.earlier;first exact Last. apply P.here.
 - exact(conj Age(conj Slot(conj Gone(conj Cause Entry)))).
Qed.
(* This is an invariant of the same actual execution, including canceled
   retained requests. A differing owner must have a concrete departure edge. *)
Theorem retained_owner_or_actual_departure q choices initial whole k older inputs states
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states)tokens stores entry labels cache query output:
 F.execution q choices initial whole k older inputs states view tokens stores entry labels cache query output ->
 forall e id,entry=Some e ->J.capture_token e=Some id ->
 T.ex_token tokens=Some id \/
 departure q choices initial whole e id(P.point_of view tokens stores entry labels cache query output).
Proof.
 move=>E. induction E as
 [initial_inputs inputs states view First Prefix History |
 k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 E IH Prefix History];move=>e id At Token.
 - discriminate At.
 - have Link:=P.link_next q choices initial whole k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 E Prefix History.
   have Trace:=F.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
   have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
   have CacheHistory:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
   have QueueHistory:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue _ _ _ _ _ _ _ _ _ CacheHistory.
   have Joint:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint _ _ _ _ _ _ _ _ QueueHistory.
   have Cases:=W.advance_cases _ _ _ _ _ At.
   destruct Cases as[Old|[Normal[[Read New]|[Read[Write New]]]]].
   + destruct(IH e id Old Token)as[Slot|Departed].
     * destruct(actual_owner_step choices k s0 tokens stores entry older i0 v0 id Joint Slot)as[Same|[Gone Cause]].
       -- left;exact Same.
       -- right. exists 0,(P.point_of v0 tokens stores entry labels cache query output),
         (P.point_of v1(T.advance_tokens k(A.lane_store v0)tokens)
         (EXFunctionHistory.EXFunctionHistory.record_issue k(A.lane_store v0)stores)
         (J.advance k(A.lane_store v0)tokens entry)
         (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(V.view_state v1))(J.advance k(A.lane_store v0)tokens entry)labels)
         (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(V.view_state v0)tokens cache)
         (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(V.view_state v0)tokens query)
         (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(V.view_state v0)query output)).
         split;first exact Link. split;first apply P.here.
         split;first exact(ltnW(W.capture_earlier _ _ _ _ _ _ Joint e Old)).
         split;first exact Slot. split;first exact Gone. split;first exact Cause. left;exact Old.
     * right. exact(departure_extend q choices initial whole e id _ _ Departed Link).
   + subst e. cbn[J.capture_token]in Token.
     destruct(actual_owner_step choices k s0 tokens stores entry older i0 v0 id Joint Token)as[Same|[Gone Cause]].
     * left;exact Same.
     * right. exists 0,(P.point_of v0 tokens stores entry labels cache query output),
       (P.point_of v1(T.advance_tokens k(A.lane_store v0)tokens)
       (EXFunctionHistory.EXFunctionHistory.record_issue k(A.lane_store v0)stores)
       (J.advance k(A.lane_store v0)tokens entry)
       (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(V.view_state v1))(J.advance k(A.lane_store v0)tokens entry)labels)
       (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(V.view_state v0)tokens cache)
       (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(V.view_state v0)tokens query)
       (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(V.view_state v0)query output)).
       split;first exact Link. split;first apply P.here. split;first exact(leqnn k).
       split;first exact Token. split;first exact Gone. split;first exact Cause. right;exact At.
   + subst e. cbn[J.capture_token]in Token.
     destruct(actual_owner_step choices k s0 tokens stores entry older i0 v0 id Joint Token)as[Same|[Gone Cause]].
     * left;exact Same.
     * right. exists 0,(P.point_of v0 tokens stores entry labels cache query output),
       (P.point_of v1(T.advance_tokens k(A.lane_store v0)tokens)
       (EXFunctionHistory.EXFunctionHistory.record_issue k(A.lane_store v0)stores)
       (J.advance k(A.lane_store v0)tokens entry)
       (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(V.view_state v1))(J.advance k(A.lane_store v0)tokens entry)labels)
       (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(V.view_state v0)tokens cache)
       (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(V.view_state v0)tokens query)
       (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(V.view_state v0)query output)).
       split;first exact Link. split;first apply P.here. split;first exact(leqnn k).
       split;first exact Token. split;first exact Gone. split;first exact Cause. right;exact At.
Qed.
Print Assumptions actual_owner_step.
Print Assumptions retained_owner_or_actual_departure.
End EXMemoryRetainedOwnerDeparture.
