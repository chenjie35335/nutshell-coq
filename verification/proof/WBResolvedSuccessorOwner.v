From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXFunctionHistory EXWBCheckerTokenHistory EXWBCheckerTokenStep IssuePredictionOwnerGhost JumpRedirectTargetTransport ActualFlatEdgeView ActualRegisterLane.
Module WBResolvedSuccessorOwner.








Record debt:=Debt{owner:nat;consume_store:Store.t;predicted_successor:bits;resolved_successor:bits}.
Definition owner_of(slot:option debt):option nat:=
 match slot with Some entry=>Some(owner entry)|None=>None end.
Definition capture (store:Store.t)(tokens:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens)(origins:nat->option Store.t):option debt:=
 if is_zero(Store.acc 1297%num store) && is_zero(Store.acc 8320%num store) &&
    ~~is_zero(Store.acc 8256%num store)
 then match NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens with
      |Some id=>Some(Debt id store(NutProof.IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.predicted origins id)(firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 41701%num store)))
      |None=>None end
 else None.
Lemma actual_slot k store tokens origins:
 owner_of(capture store tokens origins)=NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k store tokens).
Proof.
 unfold capture,owner_of,NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens. cbn[NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token].
 case:(is_zero(Store.acc 1297%num store) && is_zero(Store.acc 8320%num store) && ~~is_zero(Store.acc 8256%num store));last reflexivity.
 by case:(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens).
Qed.
(* The WB debt carries the actual resolved target, including trap/CSR priority;
   it does not replace that target with PC+4 or with the prediction. *)
Theorem actual_target choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)tokens origins entry:
 capture(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens origins=Some entry ->
 Store.acc 46586%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=resolved_successor entry /\
 resolved_successor entry=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)
 (if is_zero(Store.acc 41765%num(consume_store entry))then
 firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(if is_zero(Store.acc 41764%num(consume_store entry))then
 Store.acc 41782%num(consume_store entry)else Store.acc 41783%num(consume_store entry))
 else Store.acc 41779%num(consume_store entry)).
Proof.
 unfold capture. case Gate:(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) && is_zero(Store.acc 8320%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) && ~~is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)));last discriminate.
 case EX:(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)=>[id|];last discriminate. move=>[= <-]. cbn[resolved_successor consume_store].
 have Consume:is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=false.
 { move/andP:Gate=>[_ Active]. by move/negbTE:Active. }
 split.
 - by rewrite(NutProof.JumpRedirectTargetTransport.JumpRedirectTargetTransport.captured_target_to_ifu choices p0 p1 older i0 s0 i1 s1 before after)Consume.
 - rewrite(NutProof.JumpRedirectTargetTransport.JumpRedirectTargetTransport.actual_ex_priority before). exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent 39 _).
Qed.
Definition captured_from choices id entry:Prop:=
 exists older i0 s0 i1 s1 tokens origins,
 exists before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle id)older i0 s0,
 exists after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle id.+1)s0 i1 s1,
 NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices id s0 tokens origins /\
 capture(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens origins=Some entry.
(* A live WB owner always has its own immediately preceding actual EX-consume
   edge.  Neither queue nonemptiness nor an owner-PC equality is a premise. *)
Theorem history_pending choices k states tokens origins:
 NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens origins ->
 forall root,firrtl.LoCircuit.LoCircuit.state_at[::]states=Some root ->
 exists slot,
 owner_of slot=NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens /\
 forall entry,slot=Some entry ->
 exists id,id.+1=k /\captured_from choices id entry /\
 Store.acc 46586%num(firrtl.LoCircuit.LoCircuit.current_values root)=resolved_successor entry.
Proof.
 move=>History. destruct History as
 [initial_inputs initial k inputs states view Initialize Evaluate|
 k older i0 s0 i1 s1 tokens origins before after History Evaluate];move=>root Root.
 - exists None. split;first reflexivity. intros;discriminate.
 - have Same:root=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after.
   { have Other:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root after. rewrite Root in Other. exact(Some_inj Other). }
   subst root. exists(capture(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens origins).
   split;first exact(actual_slot k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens origins).
   move=>entry At. exists k. split;first reflexivity. split.
   + exists older,i0,s0,i1,s1,tokens,origins,before,after. exact(conj History At).
   + exact(proj1(actual_target choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after tokens origins entry At)).
Qed.
Print Assumptions actual_slot.
Print Assumptions actual_target.
Print Assumptions history_pending.
End WBResolvedSuccessorOwner.
