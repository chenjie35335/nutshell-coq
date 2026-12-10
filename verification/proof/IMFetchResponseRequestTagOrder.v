From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCacheFirstAcceptedInterval IMFetchAcceptedCacheCapture FetchCacheEnqueueIdle.
Module IMFetchResponseRequestTagOrder.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module I:=IMCacheFirstAcceptedInterval.IMCacheFirstAcceptedInterval.
Module K:=CacheIdleNoCaptureSpan.CacheIdleNoCaptureSpan.
Definition bounded k(tag:T.source):Prop:=match tag with None=>True|Some(id,_)=>Nat.lt id k end.
Lemma tag_age choices k states cache relay:
 T.history choices k states cache relay ->bounded k cache /\bounded k relay.
Proof.
 move=>History. induction History as[inputs states Init|k previous inputs states cache relay view History[Cache Relay]].
 - split;exact Logic.I.
 - unfold T.next_cache,T.selected,T.next_relay.
   destruct cache as[[ci cs]|];destruct relay as[[ri rs]|];
   destruct(is_zero(Store.acc 5630%num(A.lane_store view))),
   (is_zero(Store.acc 5851%num(A.lane_store view))),
   (is_zero(Store.acc 5860%num(A.lane_store view)));
   cbn[bounded]in Cache,Relay|-*;split;try exact Logic.I;lia.
Qed.
(* Tags follow the same successful execution edges. A relay parameter is
   retained here; actual IM direct selection proves it irrelevant internally. *)
Inductive span choices initial whole:P.point choices->T.source->P.point choices->T.source->Prop:=
| same:forall current tag,span choices initial whole current tag current tag
| step:forall first tag0 before tag after records relay,
 span choices initial whole first tag0 before tag ->S.execution choices initial whole before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 span choices initial whole first tag0 after
 (T.next_cache(P.cycle choices before)(A.lane_store(P.actual choices before))tag relay).
Lemma cycle_order choices initial whole first tag0 last tag:
 span choices initial whole first tag0 last tag ->Nat.le(P.cycle choices first)(P.cycle choices last).
Proof.
 move=>Path. induction Path as[current tag|first tag0 before tag after records relay Path IH Execution Link].
 - exact(Nat.le_refl _).
 - have Cycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Link.
   rewrite Cycle. lia.
Qed.
Theorem old_final_tag_quiet choices reset_inputs initial whole first tag0 current tag bound:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 D.domain choices initial whole ->span choices initial whole first tag0 current tag ->
 Nat.lt bound(P.cycle choices first) ->
 forall id request,tag=Some(id,request) ->Nat.le id bound ->I.quiet choices initial whole first current.
Proof.
 move=>Init Domain Path. induction Path as[current tag|first tag0 before tag after records relay Path IH Execution Link];move=>Start id request At Small.
 - exact(I.same choices initial whole current).
 - have Before:=cycle_order _ _ _ _ _ _ _ Path.
   have Direct:=IMFetchRequestDirect.IMFetchRequestDirect.actual_direct choices reset_inputs initial whole Init Domain before records Execution.
   unfold T.next_cache in At.
   case Active:(is_zero(Store.acc 5630%num(A.lane_store(P.actual choices before))))in At.
   + have Quiet:=IH Start id request At Small.
     have Unaccepted:~IMFetchAcceptedQueueHistory.IMFetchAcceptedQueueHistory.accepted(A.lane_store(P.actual choices before)).
     { move=>Accepted. have Nonzero:=proj2(IMFetchAcceptedCacheCapture.IMFetchAcceptedCacheCapture.actual_capture_iff choices reset_inputs initial whole before records Init Domain Execution)Accepted.
       rewrite Active in Nonzero. discriminate Nonzero. }
     exact(I.step choices initial whole first before after records Quiet Execution Link Unaccepted).
   + unfold T.selected in At. rewrite Direct in At. inversion At;subst id request. exfalso. lia.
Qed.
Theorem response_new_request choices reset_inputs initial whole first next current tag0 tag id request:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 D.domain choices initial whole ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole first next ->
 is_zero(Store.acc 48096%num(A.lane_store(P.actual choices first)))=false ->
 span choices initial whole next tag0 current tag ->tag=Some(id,request) ->
 is_zero(Store.acc 48096%num(A.lane_store(P.actual choices current)))=false ->Nat.lt(P.cycle choices first)id.
Proof.
 move=>Init Domain Link First Path At Enqueue.
 destruct(Nat.lt_ge_cases(P.cycle choices first)id)as[New|Old];first exact New.
 have Cycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Link.
 have Start:Nat.lt(P.cycle choices first)(P.cycle choices next)by rewrite Cycle;lia.
 have Quiet:=old_final_tag_quiet choices reset_inputs initial whole next tag0 current tag(P.cycle choices first)Init Domain Path Start id request At Old.
 have Idle:=FetchCacheEnqueueIdle.FetchCacheEnqueueIdle.enqueue_link_idle choices initial whole first next Link First.
 have[_ Clear]:=K.idle_no_enqueue choices initial whole next current(I.quiet_as_span choices reset_inputs initial whole next current Init Domain Quiet)Idle.
 rewrite Enqueue in Clear. discriminate Clear.
Qed.
Theorem response_tags_strict choices reset_inputs initial whole first next current old_tag seed_tag tag relay old_id old_request id request:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 D.domain choices initial whole ->T.history choices(P.cycle choices first)(P.previous choices first)old_tag relay ->
 old_tag=Some(old_id,old_request) ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole first next ->
 is_zero(Store.acc 48096%num(A.lane_store(P.actual choices first)))=false ->
 span choices initial whole next seed_tag current tag ->tag=Some(id,request) ->
 is_zero(Store.acc 48096%num(A.lane_store(P.actual choices current)))=false ->Nat.lt old_id id.
Proof.
 move=>Init Domain History OldTag Link First Path Tag Enqueue.
 have[Age _]:=tag_age _ _ _ _ _ History. rewrite OldTag in Age. cbn[bounded]in Age.
 have New:=response_new_request choices reset_inputs initial whole first next current seed_tag tag id request Init Domain Link First Path Tag Enqueue.
 lia.
Qed.
Theorem extend_segment choices initial whole first current:
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole first current ->
 forall cache0 relay0,T.history choices(P.cycle choices first)(P.previous choices first)cache0 relay0 ->
 exists cache relay,span choices initial whole first cache0 current cache /\
 T.history choices(P.cycle choices current)(P.previous choices current)cache relay.
Proof.
 move=>Path. induction Path as[current records Execution|first before after records Past IH Execution Link Eval];move=>cache0 relay0 History0.
 - exists cache0,relay0. exact(conj(same choices initial whole current cache0)History0).
 - have[cache[relay[Trace History]]]:=IH cache0 relay0 History0.
   exists(T.next_cache(P.cycle choices before)(A.lane_store(P.actual choices before))cache relay),
   (T.next_relay(P.cycle choices before)(A.lane_store(P.actual choices before))relay).
   split;first exact(step choices initial whole first cache0 before cache after records relay Trace Execution Link).
   destruct Link as[k older i0 s0 i1 s1 tok stores captured labels credit query output v0 v1 Actual Prefix Trace1].
   cbn[P.cycle P.previous P.actual P.point_of]in History|-*.
   exact(T.step choices k older i0 s0 cache relay v0 History).
Qed.
Theorem actual_tag_prefix choices initial whole current records:
 S.execution choices initial whole current records ->
 exists first cache relay,P.cycle choices first=0 /\span choices initial whole first None current cache /\
 T.history choices(P.cycle choices current)(P.previous choices current)cache relay.
Proof.
 move=>Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - exists(P.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None),None,None. split;first reflexivity. split;first exact(same choices initial whole _ None).
   exact(T.initialized choices reset_inputs initial Init).
 - have[first[cache[relay[Zero[Path History]]]]]:=IH.
   exists first,(T.next_cache(P.cycle choices before)(A.lane_store(P.actual choices before))cache relay),
   (T.next_relay(P.cycle choices before)(A.lane_store(P.actual choices before))relay).
   split;first exact Zero. split;first exact(step choices initial whole first None before cache after records relay Path Past Link).
   destruct Link as[k older i0 s0 i1 s1 tok stores captured labels credit query output v0 v1 Actual Prefix Trace1].
   cbn[P.cycle P.previous P.actual P.point_of]in History|-*.
   exact(T.step choices k older i0 s0 cache relay v0 History).
Qed.
Print Assumptions response_new_request.
End IMFetchResponseRequestTagOrder.
