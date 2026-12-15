From Coq Require Import List ZArith Sorting.Permutation.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require NutCoreModel FastLoEvaluation FastLoSegments KnownStoreWidths CSRReplayStaticAction CSRReplayStaticSchedule.
Module CSRReplayStaticSegments.
Local Opaque NutCoreModel.lo_module_0_stmts.
Definition with_store q store children := FastLoSegments.SegmentState
 (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_todo q)
 (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_known q)
 (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_cache q) store
 (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_types q) children.
Theorem checked_prefix_success choices phase path modules memories reads child count :
 forall q next store children,
 List.incl (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_todo q) NutCoreModel.lo_module_0_stmts ->
 FastLoEvaluation.known_cache_agrees
  (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_known q)
  (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_cache q) ->
 CSRReplayStaticSchedule.CSRReplayStaticSchedule.advance_schedule count q = Some next ->
 LoFormalExpr.LoFormalExpr.well_formed_choices choices ->
 KnownStoreWidths.KnownStoreWidths.typed_known
  (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_types q)
  (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_known q) store ->
 CSRReplayStaticAction.CSRReplayStaticAction.memories_typed memories ->
 exists next_store,
 FastLoSegments.segment_advance choices phase path modules memories reads child count (with_store q store children) =
 Some (with_store next next_store children) /\
 KnownStoreWidths.KnownStoreWidths.typed_known
  (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_types next)
  (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_known next) next_store.
Proof.
 induction count as [|count IH]; intros q next store children Included Cache Advanced Well Typed Memories.
 - cbn [CSRReplayStaticSchedule.CSRReplayStaticSchedule.advance_schedule] in Advanced.
   injection Advanced as Equal. subst next. exists store. split; [reflexivity|exact Typed].
 - destruct q as [todo known types cache]. destruct todo as [|head tail].
   + cbn [CSRReplayStaticSchedule.CSRReplayStaticSchedule.advance_schedule
      CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_step
      CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_todo] in Advanced.
     have [next_store [Run NextTyped]] := IH _ next store children Included Cache Advanced Well Typed Memories.
     exists next_store. split; last exact NextTyped.
     cbn [FastLoSegments.segment_advance FastLoSegments.segment_step with_store FastLoSegments.seg_todo].
     exact Run.
   + cbn [CSRReplayStaticSchedule.CSRReplayStaticSchedule.advance_schedule
      CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_step
      CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_todo
      CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_known
      CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_types
      CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_cache] in Advanced.
     case Pick:(FastLoEvaluation.fast_choose_action (head::tail) cache)=>[[chosen rest]|] in Advanced; last discriminate.
     case Action:(CSRReplayStaticAction.CSRReplayStaticAction.checked_action chosen types)=>[[next_types produced]|] in Advanced; last discriminate.
     have ActualPick : LoCircuit.LoCircuit.choose_action (head::tail) known = Some (chosen,rest).
     { rewrite <- (FastLoEvaluation.fast_choose_action_correct _ _ _ Cache). exact Pick. }
     have Order := LoFormalNodeEquations.LoFormalNodeEquations.choose_action_permutation _ _ _ _ ActualPick.
     have Member : List.In chosen NutCoreModel.lo_module_0_stmts.
     { apply Included. eapply Permutation_in; [apply Permutation_sym; exact Order|left; reflexivity]. }
     have Rest : List.incl rest NutCoreModel.lo_module_0_stmts.
     { move=>st InRest. apply Included. eapply Permutation_in; [apply Permutation_sym; exact Order|right; exact InRest]. }
     have Ready := LoFormalNodeEquations.LoFormalNodeEquations.choose_action_ready _ _ _ _ ActualPick.
     have [middle_store [Step MiddleTyped]] := CSRReplayStaticAction.CSRReplayStaticAction.checked_action_success
      choices phase path modules memories reads child chosen types known store children next_types produced
      Member Action Well Ready Typed Memories.
     have [next_store [Run NextTyped]] := IH
      (CSRReplayStaticSchedule.CSRReplayStaticSchedule.ScheduleState rest (produced ++ known) next_types
       (FastLoEvaluation.extend_known_cache produced cache)) next middle_store children Rest
      (FastLoEvaluation.extend_known_cache_correct produced known cache Cache) Advanced Well MiddleTyped Memories.
     exists next_store. split; last exact NextTyped.
     cbn [FastLoSegments.segment_advance FastLoSegments.segment_step with_store FastLoSegments.seg_todo
       FastLoSegments.seg_known FastLoSegments.seg_cache FastLoSegments.seg_store FastLoSegments.seg_types FastLoSegments.seg_children
       CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_todo CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_known
       CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_types CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_cache].
     rewrite Pick Step. exact Run.
Qed.
Print Assumptions checked_prefix_success.
End CSRReplayStaticSegments.
