From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require FastLoEvaluation FastLoSegments PairedLoSegments CSRReplayStaticAction CSRReplayIndexedSchedule.
Module CSRReplayPairedSchedule.
(* Reuse the proved paired selector: code lookup occurs once per batch.
   Only metadata is checked; there is no data Store or expression evaluator. *)
Record paired_schedule := PairedSchedule {
 paired_todo : seq (VarOrder.T * fstmt VarOrder.T);
 paired_known : seq VarOrder.T;
 paired_types : TE.env;
 paired_cache : VS.t
}.
Definition prepare code q := PairedSchedule
 (PairedLoSegments.pair_segment_code code (CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_todo q))
 (CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_known q)
 (CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_types q)
 (CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_cache q).
Definition erase q := CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.IndexedSchedule
 (map fst (paired_todo q)) (paired_known q) (paired_types q) (paired_cache q).
Definition paired_step q : option paired_schedule := match paired_todo q with
 | [::] => Some q
 | _ => match PairedLoSegments.paired_choose (paired_todo q) (paired_cache q) with
   | Some (chosen,rest) => match CSRReplayStaticAction.CSRReplayStaticAction.checked_action chosen.2 (paired_types q) with
     | Some (types,produced) => Some (PairedSchedule rest (produced ++ paired_known q) types
       (FastLoEvaluation.extend_known_cache produced (paired_cache q)))
     | None => None end
   | None => None end end.
Fixpoint paired_loop count q : option paired_schedule := match count with
 | 0 => Some q | S count => match paired_step q with Some next => paired_loop count next | None => None end end.
Local Opaque FastLoSegments.indexed_choose PairedLoSegments.paired_choose.
Lemma paired_step_prepare code q : paired_step (prepare code q) =
 match CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_step code q with
 | Some next => Some (prepare code next) | None => None end.
Proof.
 destruct q as [ids known types cache]. destruct ids as [|id ids]; first reflexivity.
 unfold paired_step at 1. unfold prepare at 1.
 cbn [PairedLoSegments.pair_segment_code map paired_todo paired_known paired_types paired_cache
  CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_step
  CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_todo CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_known
  CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_types CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_cache].
 have Choose:=PairedLoSegments.paired_choose_map code (id::ids) cache.
 cbn [PairedLoSegments.pair_segment_code map] in Choose. rewrite Choose.
 case Pick:(FastLoSegments.indexed_choose code (id::ids) cache)=>[[chosen rest]|]; last reflexivity.
 case Check:(CSRReplayStaticAction.CSRReplayStaticAction.checked_action (code chosen) types)=>[[next_types produced]|]; reflexivity.
Qed.
Lemma paired_loop_prepare code count : forall q,
 paired_loop count (prepare code q) =
 match CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_advance code count q with
 | Some next => Some (prepare code next) | None => None end.
Proof.
 induction count as [|count IH]; intro q; first reflexivity.
 cbn [paired_loop CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_advance].
 rewrite paired_step_prepare.
 case Step:(CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_step code q)=>[next|]; last reflexivity.
 exact (IH next).
Qed.
Lemma erase_prepare code q : erase (prepare code q) = q.
Proof.
 destruct q. unfold erase,prepare.
 cbn [paired_todo paired_known paired_types paired_cache
  CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_todo CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_known
  CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_types CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_cache].
 rewrite PairedLoSegments.erase_pair_segment_code. reflexivity.
Qed.
Definition paired_advance code count q := match count with
 | 0 => Some q | S _ => match paired_loop count (prepare code q) with Some next => Some (erase next) | None => None end end.
Theorem paired_advance_correct code count q : paired_advance code count q =
 CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_advance code count q.
Proof.
 destruct count as [|count]; first reflexivity.
 unfold paired_advance. rewrite paired_loop_prepare.
 case Run:(CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_advance code (S count) q)=>[next|]; last reflexivity.
 rewrite erase_prepare. reflexivity.
Qed.
Print Assumptions paired_step_prepare.
Print Assumptions paired_advance_correct.
End CSRReplayPairedSchedule.
