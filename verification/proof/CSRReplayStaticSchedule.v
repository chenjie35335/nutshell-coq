From Coq Require Import List ZArith Sorting.Permutation.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel FastLoEvaluation KnownStoreWidths CSRReplayStaticAction.
Module CSRReplayStaticSchedule.
Local Opaque NutCoreModel.lo_module_0_stmts.
Fixpoint check_schedule fuel todo known types cache : option (TE.env * seq VarOrder.T) :=
 match todo with
 | [::] => Some (types,known)
 | _ => match fuel with
   | 0 => None
   | S fuel => match FastLoEvaluation.fast_choose_action todo cache with
     | None => None
     | Some (chosen,rest) => match CSRReplayStaticAction.CSRReplayStaticAction.checked_action chosen types with
       | None => None
       | Some (next_types,produced) => check_schedule fuel rest (produced ++ known) next_types
         (FastLoEvaluation.extend_known_cache produced cache)
       end
     end
   end
 end.
Theorem checked_schedule_success choices phase path modules memories reads child fuel :
 forall todo known types cache store children final_types final_known,
 List.incl todo NutCoreModel.lo_module_0_stmts ->
 FastLoEvaluation.known_cache_agrees known cache ->
 check_schedule fuel todo known types cache = Some (final_types,final_known) ->
 LoFormalExpr.LoFormalExpr.well_formed_choices choices ->
 KnownStoreWidths.KnownStoreWidths.typed_known types known store ->
 CSRReplayStaticAction.CSRReplayStaticAction.memories_typed memories ->
 exists final_store,
 LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child fuel todo known store types children =
 Some (final_store,final_types,final_known,children) /\
 KnownStoreWidths.KnownStoreWidths.typed_known final_types final_known final_store.
Proof.
 induction fuel as [|fuel IH]; intros todo known types cache store children final_types final_known Included Cache Checked Well Typed Memories.
 - destruct todo as [|head tail]; cbn [check_schedule] in Checked; last discriminate.
   injection Checked as Types Known. subst final_types final_known.
   exists store. split; [reflexivity|exact Typed].
 - destruct todo as [|head tail].
   + cbn [check_schedule] in Checked. injection Checked as Types Known. subst final_types final_known.
     exists store. split; [reflexivity|exact Typed].
   + cbn [check_schedule] in Checked.
     case Pick:(FastLoEvaluation.fast_choose_action (head::tail) cache)=>[[chosen rest]|] in Checked; last discriminate.
     case Action:(CSRReplayStaticAction.CSRReplayStaticAction.checked_action chosen types)=>[[next_types produced]|] in Checked; last discriminate.
     have ActualPick : LoCircuit.LoCircuit.choose_action (head::tail) known = Some (chosen,rest).
     { rewrite <- (FastLoEvaluation.fast_choose_action_correct (head::tail) known cache Cache). exact Pick. }
     have Order := LoFormalNodeEquations.LoFormalNodeEquations.choose_action_permutation (head::tail) known chosen rest ActualPick.
     have Member : List.In chosen NutCoreModel.lo_module_0_stmts.
     { apply Included. eapply Permutation_in; [apply Permutation_sym; exact Order|left; reflexivity]. }
     have Rest : List.incl rest NutCoreModel.lo_module_0_stmts.
     { move=>st InRest. apply Included. eapply Permutation_in; [apply Permutation_sym; exact Order|right; exact InRest]. }
     have Ready := LoFormalNodeEquations.LoFormalNodeEquations.choose_action_ready (head::tail) known chosen rest ActualPick.
     have [next_store [Step NextTyped]] := CSRReplayStaticAction.CSRReplayStaticAction.checked_action_success
      choices phase path modules memories reads child chosen types known store children next_types produced
      Member Action Well Ready Typed Memories.
     have [final_store [Run FinalTyped]] := IH rest (produced ++ known) next_types
      (FastLoEvaluation.extend_known_cache produced cache) next_store children final_types final_known Rest
      (FastLoEvaluation.extend_known_cache_correct produced known cache Cache) Checked Well NextTyped Memories.
     exists final_store. split; last exact FinalTyped.
     change ((match LoCircuit.LoCircuit.choose_action (head::tail) known with
      | Some (chosen,rest) => match LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child chosen store types children with
        | Some (new_store,new_types,new_known,new_children) => LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child fuel rest (new_known ++ known) new_store new_types new_children
        | None => None end
      | None => None end) = Some (final_store,final_types,final_known,children)).
     rewrite ActualPick Step. exact Run.
Qed.
Print Assumptions checked_schedule_success.

(* Prefixes can be computed in bounded batches without evaluating data words. *)
Record schedule_state := ScheduleState {
 schedule_todo : seq (fstmt VarOrder.T);
 schedule_known : seq VarOrder.T;
 schedule_types : TE.env;
 schedule_cache : VS.t
}.
Definition schedule_step q : option schedule_state :=
 match schedule_todo q with
 | [::] => Some q
 | _ => match FastLoEvaluation.fast_choose_action (schedule_todo q) (schedule_cache q) with
   | Some (chosen,rest) => match CSRReplayStaticAction.CSRReplayStaticAction.checked_action chosen (schedule_types q) with
     | Some (types,produced) => Some (ScheduleState rest (produced ++ schedule_known q) types
       (FastLoEvaluation.extend_known_cache produced (schedule_cache q)))
     | None => None end
   | None => None end
 end.
Fixpoint advance_schedule count q : option schedule_state :=
 match count with 0 => Some q | S count =>
 match schedule_step q with Some next => advance_schedule count next | None => None end end.
Lemma schedule_step_composes q next : schedule_step q = Some next -> forall fuel,
 check_schedule (S fuel) (schedule_todo q) (schedule_known q) (schedule_types q) (schedule_cache q) =
 check_schedule fuel (schedule_todo next) (schedule_known next) (schedule_types next) (schedule_cache next).
Proof.
 destruct q as [todo known types cache]. destruct todo as [|head tail].
 - cbn [schedule_step schedule_todo] => Same. injection Same as Equal. subst next. intro fuel. destruct fuel; reflexivity.
 - cbn [schedule_step schedule_todo schedule_known schedule_types schedule_cache].
   case Pick:(FastLoEvaluation.fast_choose_action (head::tail) cache)=>[[chosen rest]|]; last discriminate.
   case Action:(CSRReplayStaticAction.CSRReplayStaticAction.checked_action chosen types)=>[[next_types produced]|]; last discriminate.
   move=>Same. injection Same as Equal. subst next. intro fuel.
   cbn [check_schedule schedule_todo schedule_known schedule_types schedule_cache]. rewrite Pick Action. reflexivity.
Qed.
Theorem advance_schedule_composes count : forall q next,
 advance_schedule count q = Some next -> forall fuel,
 check_schedule (count+fuel) (schedule_todo q) (schedule_known q) (schedule_types q) (schedule_cache q) =
 check_schedule fuel (schedule_todo next) (schedule_known next) (schedule_types next) (schedule_cache next).
Proof.
 induction count as [|count IH]; intros q next Advanced fuel.
 - cbn [advance_schedule] in Advanced. injection Advanced as Equal. subst next. reflexivity.
 - cbn [advance_schedule] in Advanced.
   case Step:(schedule_step q)=>[middle|] in Advanced; last discriminate.
   rewrite addSn (schedule_step_composes q middle Step).
   exact (IH middle next Advanced fuel).
Qed.
Print Assumptions advance_schedule_composes.
End CSRReplayStaticSchedule.
