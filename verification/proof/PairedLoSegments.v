From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import FastLoEvaluation FastLoSegments.

(* The statement lookup is performed once at segment entry. A checkpoint still
   contains only IDs: paired payloads are erased again before returning. *)
Definition pair_segment_code (code : segment_code) (ids : seq VarOrder.T) :
 seq (VarOrder.T * firrtl.LoCircuit.LoCircuit.stmt) := map (fun identifier => (identifier,code identifier)) ids.
Record paired_segment := PairedSegment {
 pair_todo : seq (VarOrder.T * firrtl.LoCircuit.LoCircuit.stmt);
 pair_known : seq VarOrder.T;
 pair_cache : VS.t;
 pair_store : Store.t;
 pair_types : TE.env;
 pair_children : firrtl.LoCircuit.LoCircuit.circuit_state
}.
Definition prepare_paired code q :=
 PairedSegment (pair_segment_code code (idx_todo q)) (idx_known q) (idx_cache q)
 (idx_store q) (idx_types q) (idx_children q).
Definition erase_paired q :=
 IndexedSegment (map fst (pair_todo q)) (pair_known q) (pair_cache q)
 (pair_store q) (pair_types q) (pair_children q).

Fixpoint paired_choose todo cache : option ((VarOrder.T * firrtl.LoCircuit.LoCircuit.stmt) * seq (VarOrder.T * firrtl.LoCircuit.LoCircuit.stmt)) :=
 match todo with
 | [::] => None
 | (identifier,statement)::rest =>
   if fast_action_ready statement cache then Some ((identifier,statement),rest)
   else match paired_choose rest cache with
   | Some(chosen,remaining) => Some(chosen,(identifier,statement)::remaining)
   | None => None end end.
Lemma paired_choose_map code ids cache :
 paired_choose (pair_segment_code code ids) cache =
 match indexed_choose code ids cache with
 | Some(identifier,remaining) => Some((identifier,code identifier),pair_segment_code code remaining)
 | None => None end.
Proof.
 elim: ids => [|identifier rest IH]; first reflexivity.
 cbn [pair_segment_code map paired_choose indexed_choose].
 case: (fast_action_ready (code identifier) cache); first reflexivity.
 rewrite IH. case: (indexed_choose code rest cache) => [[chosen remaining]|]; reflexivity.
Qed.

Local Opaque indexed_choose paired_choose.
Definition paired_step choices phase path modules memories reads child q : option paired_segment :=
 match pair_todo q with
 | [::] => Some q
 | _ => match paired_choose (pair_todo q) (pair_cache q) with
 | None => None
 | Some(chosen,remaining) =>
   match firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child chosen.2
   (pair_store q) (pair_types q) (pair_children q) with
   | None => None
   | Some(store,types,produced,children) => Some
     (PairedSegment remaining (produced ++ pair_known q)
     (extend_known_cache produced (pair_cache q)) store types children)
   end end end.
Fixpoint paired_loop choices phase path modules memories reads child count q : option paired_segment :=
 match count with
 | O => Some q
 | S remaining => match paired_step choices phase path modules memories reads child q with
 | Some next => paired_loop choices phase path modules memories reads child remaining next
 | None => None end end.

Lemma paired_step_prepare choices phase path modules memories reads child code q :
 paired_step choices phase path modules memories reads child (prepare_paired code q) =
 match indexed_step choices phase path modules memories reads child code q with
 | Some next => Some (prepare_paired code next) | None => None end.
Proof.
 destruct q as [ids known cache store types children].
 destruct ids as [|identifier rest]; first reflexivity.
 unfold paired_step at 1. unfold prepare_paired at 1.
 cbn [pair_segment_code map indexed_step pair_todo pair_known pair_cache pair_store pair_types pair_children
 idx_todo idx_known idx_cache idx_store idx_types idx_children].
 have Choose := paired_choose_map code (identifier::rest) cache.
 cbn [pair_segment_code map] in Choose.
 rewrite Choose.
 case: (indexed_choose code (identifier::rest) cache) => [[chosen remaining]|]; last reflexivity.
 case: (firrtl.LoFormalCircuit.LoFormalCircuit.settle_action _ _ _ _ _ _ _ _ _ _ _) => [[[[next_store next_types] produced] next_children]|]; reflexivity.
Qed.
Theorem paired_loop_prepare choices phase path modules memories reads child code count :
 forall q,
 paired_loop choices phase path modules memories reads child count (prepare_paired code q) =
 match indexed_advance choices phase path modules memories reads child code count q with
 | Some next => Some (prepare_paired code next) | None => None end.
Proof.
 elim: count => [|count IH] q; first reflexivity.
 cbn [paired_loop indexed_advance]. rewrite paired_step_prepare.
 case: (indexed_step _ _ _ _ _ _ _ _ q) => [next|]; last reflexivity.
 exact (IH next).
Qed.
Lemma erase_pair_segment_code code ids : map fst (pair_segment_code code ids) = ids.
Proof.
 elim: ids => [|identifier rest IH]; first reflexivity.
 cbn [pair_segment_code map]. rewrite IH. reflexivity.
Qed.
Lemma erase_prepare_paired code q : erase_paired (prepare_paired code q) = q.
Proof.
 destruct q as [ids known cache store types children].
 unfold erase_paired, prepare_paired.
 cbn [pair_todo pair_known pair_cache pair_store pair_types pair_children
 idx_todo idx_known idx_cache idx_store idx_types idx_children].
 rewrite erase_pair_segment_code. reflexivity.
Qed.

Definition paired_advance choices phase path modules memories reads child code count q : option indexed_segment :=
 match count with
 | O => Some q
 | S _ => match paired_loop choices phase path modules memories reads child count (prepare_paired code q) with
 | Some next => Some (erase_paired next) | None => None end end.

(* Equality covers every indexed segment and every choice function. In
   particular, no cache-agreement, reachability, or success premise is added. *)
Theorem paired_advance_correct choices phase path modules memories reads child code count q :
 paired_advance choices phase path modules memories reads child code count q =
 indexed_advance choices phase path modules memories reads child code count q.
Proof.
 destruct count as [|count]; first reflexivity.
 unfold paired_advance. rewrite paired_loop_prepare.
 case: (indexed_advance _ _ _ _ _ _ _ _ _ q) => [next|]; last reflexivity.
 rewrite erase_prepare_paired. reflexivity.
Qed.

Print Assumptions paired_choose_map.
Print Assumptions paired_step_prepare.
Print Assumptions paired_advance_correct.
