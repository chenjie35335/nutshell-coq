From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require FastLoEvaluation FastLoSegments CSRReplayStaticAction CSRReplayStaticSchedule.
Module CSRReplayIndexedSchedule.
(* Statement identifiers avoid duplicating the complete AST in checkpoints.
   decode uses the existing actual code map and preserves first-ready order. *)
Record indexed_schedule := IndexedSchedule {
 indexed_todo : seq VarOrder.T;
 indexed_known : seq VarOrder.T;
 indexed_types : TE.env;
 indexed_cache : VS.t
}.
Definition decode (code : FastLoSegments.segment_code) q :=
 CSRReplayStaticSchedule.CSRReplayStaticSchedule.ScheduleState
 (map code (indexed_todo q)) (indexed_known q) (indexed_types q) (indexed_cache q).
Definition indexed_step (code : FastLoSegments.segment_code) q : option indexed_schedule :=
 match indexed_todo q with
 | [::] => Some q
 | _ => match FastLoSegments.indexed_choose code (indexed_todo q) (indexed_cache q) with
   | Some (chosen,rest) => match CSRReplayStaticAction.CSRReplayStaticAction.checked_action (code chosen) (indexed_types q) with
     | Some (types,produced) => Some (IndexedSchedule rest (produced ++ indexed_known q) types
       (FastLoEvaluation.extend_known_cache produced (indexed_cache q)))
     | None => None end
   | None => None end
 end.
Fixpoint indexed_advance code count q : option indexed_schedule :=
 match count with 0 => Some q | S count =>
 match indexed_step code q with Some next => indexed_advance code count next | None => None end end.
Local Opaque FastLoEvaluation.fast_choose_action FastLoSegments.indexed_choose.
Lemma indexed_step_decode code q :
 CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_step (decode code q) =
 option_map (decode code) (indexed_step code q).
Proof.
 destruct q as [ids known types cache]. destruct ids as [|id ids]; first reflexivity.
 unfold decode, CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_step, indexed_step.
 cbn [map CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_todo CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_known
  CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_types CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_cache
  indexed_todo indexed_known indexed_types indexed_cache].
 rewrite (FastLoSegments.indexed_choose_decode code (id::ids) cache).
 case Pick:(FastLoSegments.indexed_choose code (id::ids) cache)=>[[chosen rest]|]; last reflexivity.
 case Check:(CSRReplayStaticAction.CSRReplayStaticAction.checked_action (code chosen) types)=>[[next_types produced]|]; reflexivity.
Qed.
Theorem indexed_advance_decode code count : forall q,
 CSRReplayStaticSchedule.CSRReplayStaticSchedule.advance_schedule count (decode code q) =
 option_map (decode code) (indexed_advance code count q).
Proof.
 induction count as [|count IH]; intro q; first reflexivity.
 cbn [CSRReplayStaticSchedule.CSRReplayStaticSchedule.advance_schedule indexed_advance].
 rewrite indexed_step_decode.
 case Step:(indexed_step code q)=>[next|]; last reflexivity.
 cbn [option_map]. exact (IH next).
Qed.
Print Assumptions indexed_step_decode.
Print Assumptions indexed_advance_decode.
End CSRReplayIndexedSchedule.
