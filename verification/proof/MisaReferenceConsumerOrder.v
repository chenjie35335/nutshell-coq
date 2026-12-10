From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From NutProof Require MisaReferenceOwnerLedger EXWBCheckerTokenOrder EXWBCheckerTokenHistory MscratchPendingEffect.
Module MisaReferenceConsumerOrder.
Module Q:=MisaReferenceOwnerLedger.MisaReferenceOwnerLedger.
Module S:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module O:=EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.
Module E:=MscratchPendingEffect.MscratchPendingEffect.
Definition before_last(last:option nat)(event:E.effect):Prop:=
 forall id,E.effect_ex_token event=Some id ->exists latest,last=Some latest /\Nat.le id latest.
(* The remembered last checker owner is generated with the exact token
   transitions of Q.history; all physical Ref events remain attached to it. *)
Theorem history_order choices cycle states tokens origin dut reference:
 Q.history choices cycle states tokens origin dut reference ->
 exists last,O.token_order cycle last tokens /\List.Forall(before_last last)reference.
Proof.
 move=>History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin dut reference v0 v1 History IH Evaluate].
 - exists None. split;[exact(O.empty_token_order k)|constructor].
 - have[last[Order Bound]]:=IH.
   exists(O.remember_checker last tokens). split.
   + exact(O.advance_preserves_token_order k(ActualRegisterLane.ActualRegisterLane.lane_store v0)last tokens Order).
   + constructor.
     * unfold before_last. move=>id Owner.
       change(S.checker_token tokens=Some id)in Owner.
       exists id. split;last exact(Nat.le_refl id).
       by rewrite /O.remember_checker Owner.
     * apply(List.Forall_forall). move=>event Member id Owner.
       have Prior:=(proj1(List.Forall_forall _ _)Bound)event Member id Owner.
       destruct Prior as[previous[Last LE]].
       case Checker:(S.checker_token tokens)=>[current|].
       -- exists current. split;first by rewrite /O.remember_checker Checker.
          have LT:=O.checker_after_last_seen k last tokens previous current Order Last Checker. lia.
       -- exists previous. split;first by rewrite /O.remember_checker Checker Last. exact LE.
Qed.
Theorem prior_consumers_strictly_older choices cycle states tokens origin dut reference current:
 Q.history choices cycle states tokens origin dut reference ->S.checker_token tokens=Some current ->
 forall event,List.In event reference ->forall earlier,
 E.effect_ex_token event=Some earlier ->Nat.lt earlier current.
Proof.
 move=>History Checker event Member earlier Owner.
 have[last[Order Bound]]:=history_order choices cycle states tokens origin dut reference History.
 have[previous[Last LE]]:=(proj1(List.Forall_forall _ _)Bound)event Member earlier Owner.
 have LT:=O.checker_after_last_seen cycle last tokens previous current Order Last Checker. lia.
Qed.
(* The pending checker owner cannot already have changed the reference
   register through any earlier recorded consuming event. This excludes
   double-consumption, while retaining arbitrary bubbles/reset/flush. *)
Corollary checker_owner_not_already_consumed choices cycle states tokens origin dut reference current:
 Q.history choices cycle states tokens origin dut reference ->S.checker_token tokens=Some current ->
 forall event,List.In event reference ->E.effect_ex_token event<>Some current.
Proof.
 move=>History Checker event Member Owner.
 have LT:=prior_consumers_strictly_older choices cycle states tokens origin dut reference current History Checker event Member current Owner. lia.
Qed.
Print Assumptions history_order.
Print Assumptions prior_consumers_strictly_older.
Print Assumptions checker_owner_not_already_consumed.
End MisaReferenceConsumerOrder.
