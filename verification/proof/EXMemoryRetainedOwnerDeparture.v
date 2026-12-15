From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportExecutionAncestorFacts EXMemoryNormalPendingOwnerMinimalFacts EXMemoryReportJointWitness DUTIssueCaptureProgress.
Module EXMemoryRetainedOwnerDeparture.









Definition loss_cause(store:Store.t):Prop:=
 is_zero(Store.acc 1297%num store)=false \/is_zero(Store.acc 8381%num store)=false \/
 is_zero(Store.acc 8256%num store)=false.
Definition departure q choices initial whole(e:NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture)id(finish:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 exists n loss next,
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole loss next /\ NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole n next finish /\
 NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e<=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices loss /\
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices loss)=Some id /\
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices next)<>Some id /\
 loss_cause(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices loss)) /\
 (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices loss=Some e \/
 NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices loss)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices loss))(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices loss)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices loss)=Some e).
(* A fresh issue cannot silently replace a live owner: actual issue capture
   with occupied EX implies EX consume. Reset/flush/consume stay distinct. *)
Lemma actual_owner_step choices k states tokens stores entry previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)id:
 NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k states tokens stores entry ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=Some id \/
 (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)<>Some id /\loss_cause(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>History Slot.
 have Origin:=NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.projects_same_origin _ _ _ _ _ _ History.
 have Valid:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens
 (NutProof.EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_tokens _ _ _ _ _ Origin)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Live:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.slot_live view tokens id Valid Slot.
 have Cause:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=Some id \/loss_cause(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
 { case Reset:(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last by right;left.
   case Flush:(is_zero(Store.acc 8381%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last by right;right;left.
   case Consume:(is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last by right;right;right.
   case Issue:(is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
   - left. by cbn[NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token];rewrite Reset Flush Issue Consume Slot.
   - have LiveZero:is_zero(Store.acc 8009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Live.
     have Progress:=DUTIssueCaptureProgress.ICP.issue_capture_with_live_ex_advances_wb choices _ _ _ _ view Issue LiveZero.
     rewrite Consume in Progress. discriminate Progress. }
 destruct Cause as[Same|Cause];first by left.
 case Next:(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)tokens))=>[nextid|].
 - destruct(Nat.eq_dec nextid id)as[Same|Different].
   + subst nextid. left;reflexivity.
   + right. split;last exact Cause. move=>Equal. injection Equal as Same. exact(Different Same).
 - right. split;last exact Cause. discriminate.
Qed.
Lemma departure_extend q choices initial whole e id p next:
 departure q choices initial whole e id p ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole p next ->
 departure q choices initial whole e id next.
Proof.
 move=>[n[loss[after[Link[Chain[Age[Slot[Gone[Cause Entry]]]]]]]]]Last.
 exists(Nat.add n 1),loss,after. split;first exact Link. split.
 - apply(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.compose q choices initial whole n 1 after p next Chain).
   eapply NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.earlier;first exact Last. apply NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here.
 - exact(conj Age(conj Slot(conj Gone(conj Cause Entry)))).
Qed.
(* This is an invariant of the same actual execution, including canceled
   retained requests. A differing owner must have a concrete departure edge. *)
Theorem retained_owner_or_actual_departure q choices initial whole k older inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states)tokens stores entry labels cache query output:
 NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k older inputs states view tokens stores entry labels cache query output ->
 forall e id,entry=Some e ->NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id \/
 departure q choices initial whole e id(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output).
Proof.
 move=>E. induction E as
 [initial_inputs inputs states view First Prefix History |
 k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 E IH Prefix History];move=>e id At Token.
 - discriminate At.
 - have Link:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link_next q choices initial whole k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 E Prefix History.
   have Trace:=NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
   have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
   have CacheHistory:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
   have QueueHistory:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue _ _ _ _ _ _ _ _ _ CacheHistory.
   have Joint:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint _ _ _ _ _ _ _ _ QueueHistory.
   have Cases:=NutProof.EXMemoryReportJointWitness.EXMemoryReportJointWitness.advance_cases _ _ _ _ _ At.
   destruct Cases as[Old|[Normal[[Read New]|[Read[Write New]]]]].
   + destruct(IH e id Old Token)as[Slot|Departed].
     * destruct(actual_owner_step choices k s0 tokens stores entry older i0 v0 id Joint Slot)as[Same|[Gone Cause]].
       -- left;exact Same.
       -- right. exists 0,(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of v0 tokens stores entry labels cache query output),
         (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of v1(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)
         (EXFunctionHistory.EXFunctionHistory.record_issue k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)
         (NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)
         (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)labels)
         (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens cache)
         (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens query)
         (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)query output)).
         split;first exact Link. split;first apply NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here.
         split;first exact(ltnW(NutProof.EXMemoryReportJointWitness.EXMemoryReportJointWitness.capture_earlier _ _ _ _ _ _ Joint e Old)).
         split;first exact Slot. split;first exact Gone. split;first exact Cause. left;exact Old.
     * right. exact(departure_extend q choices initial whole e id _ _ Departed Link).
   + subst e. cbn[NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token]in Token.
     destruct(actual_owner_step choices k s0 tokens stores entry older i0 v0 id Joint Token)as[Same|[Gone Cause]].
     * left;exact Same.
     * right. exists 0,(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of v0 tokens stores entry labels cache query output),
       (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of v1(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)
       (EXFunctionHistory.EXFunctionHistory.record_issue k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)
       (NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)
       (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)labels)
       (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens cache)
       (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens query)
       (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)query output)).
       split;first exact Link. split;first apply NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here. split;first exact(leqnn k).
       split;first exact Token. split;first exact Gone. split;first exact Cause. right;exact At.
   + subst e. cbn[NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token]in Token.
     destruct(actual_owner_step choices k s0 tokens stores entry older i0 v0 id Joint Token)as[Same|[Gone Cause]].
     * left;exact Same.
     * right. exists 0,(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of v0 tokens stores entry labels cache query output),
       (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of v1(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)
       (EXFunctionHistory.EXFunctionHistory.record_issue k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)
       (NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)
       (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)labels)
       (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens cache)
       (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens query)
       (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)query output)).
       split;first exact Link. split;first apply NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here. split;first exact(leqnn k).
       split;first exact Token. split;first exact Gone. split;first exact Cause. right;exact At.
Qed.
Print Assumptions actual_owner_step.
Print Assumptions retained_owner_or_actual_departure.
End EXMemoryRetainedOwnerDeparture.
