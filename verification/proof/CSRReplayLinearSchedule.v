From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require FastLoEvaluation CSRReplayStaticAction CSRReplayStaticSchedule.
Module CSRReplayLinearSchedule.
(* A candidate topological order is checked head by head. This certificate
   concerns that order; original-order totality requires a separate proof. *)
Fixpoint linear_check (code : VarOrder.T -> fstmt VarOrder.T) ids known types cache : option (TE.env * seq VarOrder.T) :=
 match ids with
 | [::] => Some (types,known)
 | id::rest => if FastLoEvaluation.fast_action_ready (code id) cache then
   match CSRReplayStaticAction.CSRReplayStaticAction.checked_action (code id) types with
   | Some (next_types,produced) => linear_check code rest (produced ++ known) next_types
     (FastLoEvaluation.extend_known_cache produced cache)
   | None => None end else None
 end.
Local Opaque FastLoEvaluation.fast_action_ready.
Theorem linear_is_checked_schedule code ids : forall known types cache final_types final_known,
 linear_check code ids known types cache = Some (final_types,final_known) ->
 CSRReplayStaticSchedule.CSRReplayStaticSchedule.check_schedule (size ids) (map code ids) known types cache =
 Some (final_types,final_known).
Proof.
 induction ids as [|id ids IH]; intros known types cache final_types final_known Run.
 - exact Run.
 - cbn [linear_check] in Run.
   case Ready:(FastLoEvaluation.fast_action_ready (code id) cache) in Run; last discriminate.
   case Action:(CSRReplayStaticAction.CSRReplayStaticAction.checked_action (code id) types)=>[[next_types produced]|] in Run; last discriminate.
   cbn [size map CSRReplayStaticSchedule.CSRReplayStaticSchedule.check_schedule FastLoEvaluation.fast_choose_action].
   rewrite Ready Action. exact (IH _ _ _ _ _ Run).
Qed.
Print Assumptions linear_is_checked_schedule.
End CSRReplayLinearSchedule.
