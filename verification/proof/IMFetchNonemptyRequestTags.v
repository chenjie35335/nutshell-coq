From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FetchQueuePCPNPCRequestOwner FetchRequestUserOrigin FetchRequestNextPC IMFetchAcceptedQueueHistory IMFetchRequestDirect FetchCacheResponseEnqueueClear CacheNoCaptureIdleStep CacheFakeProtocolBindings CacheFakeProtocolInitialization FetchQueuePNPCJointHistory FetchRequestTagReachedPrefix FetchRequestTagHistory FetchRequestQueueJointHistory FrontendIMInstructionDomain LoadSynchronizedReceiptExecution ActualFlatEdgeView ActualRegisterLane.
Module IMFetchNonemptyRequestTags.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module B:=CacheFakeProtocolBindings.CacheFakeProtocolBindings.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module K:=FetchRequestTagReachedPrefix.FetchRequestTagReachedPrefix.
Module Physical:=FetchQueuePNPCJointHistory.FetchQueuePNPCJointHistory.
Module H:=IMFetchAcceptedQueueHistory.IMFetchAcceptedQueueHistory.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module Direct:=IMFetchRequestDirect.IMFetchRequestDirect.
Definition idle_previous previous:Prop:=exists root,C.state_at[::]previous=Some root /\Store.acc 5591%num(C.next_registers root)=zeros 3.
Definition entries_tagged(q:J.queue):Prop:=forall p entry,q p=Some entry ->exists id request,J.request_tag entry=Some(id,request).
Definition joint choices initial whole k previous cache relay q:Prop:=
 H.joint choices initial whole k previous cache relay q /\(cache=None ->idle_previous previous) /\entries_tagged q.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma idle_current{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 idle_previous previous ->Store.acc 5591%num(A.lane_store view)=zeros 3.
Proof.
 move=>[root[Root Idle]].
 have Carry:=A.lane_current_carry view 5591%num 3 158%num B.state_decl_prefix B.state_decl_suffix root Root B.state_decl_split B.state_decl_after CacheFakeProtocolInitialization.CacheFakeProtocolInitialization.state_pending_frame.
 by rewrite Carry Idle.
Qed.
Lemma entries_advance k store cache q reset head enq:
 entries_tagged q ->(cache=None ->is_zero(Store.acc 48096%num store)=true) ->
 Store.acc 48096%num store=[::enq] ->
 entries_tagged(J.update q reset head enq(J.Entry k store cache)).
Proof.
 move=>Old Empty Enq p entry At. unfold J.update in At. destruct reset;first discriminate At.
 case Fresh:(enq&&(p==head))in At.
 - inversion At;subst entry. destruct cache as[[id request]|]eqn:Cache.
   + by exists id,request.
   + have Clear:=Empty Logic.eq_refl. rewrite Enq in Clear.
     destruct enq;[discriminate Clear|discriminate Fresh].
 - exact(Old p entry At).
Qed.
Theorem actual_prefix choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 exists cache relay q,joint choices initial whole(P.cycle choices current)(P.previous choices current)cache relay q.
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - exists None,None,J.cleared. split.
   + split.
     * split;first exact(Physical.initialized choices reset_inputs initial Init).
       split;first exact I. split;first exact I. move=>p entry At. discriminate At.
     * split;first exact I. move=>p entry At. discriminate At.
   + split.
     * move=>_. have[root[Root[_ Next]]]:=CacheFakeProtocolInitialization.CacheFakeProtocolInitialization.state_initial_zero choices reset_inputs initial Init.
       exists root. exact(conj Root Next).
     * move=>p entry At. discriminate At.
 - destruct IH as[cache[relay[q[[History[Cache Entries]][Empty Tagged]]]]].
   have Reached:=H.current_reached choices initial whole before records Past.
   have Select:=Direct.actual_direct choices reset_sample initial whole Initialize Domain before records Past.
   have Accepted:=Direct.actual_cache_capture_accepted choices reset_sample initial whole Initialize Domain before records Past.
   destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels credit query output v0 v1 Actual Prefix Trace1].
   cbn[P.point_of P.cycle P.previous P.actual]in History,Reached,Select,Accepted,Empty|-*.
   have NoTagIdle:cache=None ->Store.acc 5591%num(A.lane_store v0)=zeros 3.
   { move=>NoneTag. exact(idle_current v0(Empty NoneTag)). }
   destruct History as[PhysicalHistory[ReachCache[ReachRelay ReachEntries]]].
   have[head[enq[reset[_[_[Enq[_ NextPhysical]]]]]]]:=Physical.actual_step choices k older i0 s0 cache relay q v0 PhysicalHistory.
   have[NextCache NextRelay]:=K.tags_advance choices initial whole k(A.lane_store v0)cache relay Reached ReachCache ReachRelay.
   have NextReachedEntries:=K.entries_advance choices initial whole k(A.lane_store v0)cache q reset head enq Reached ReachCache ReachEntries.
   exists(T.next_cache k(A.lane_store v0)cache relay),(T.next_relay k(A.lane_store v0)relay),
    (J.update q reset head enq(J.Entry k(A.lane_store v0)cache)).
   split.
   + split.
     * exact(conj NextPhysical(conj NextCache(conj NextRelay NextReachedEntries))).
     * split.
       -- exact(H.advance_cache k(A.lane_store v0)cache relay Cache Select Accepted).
       -- exact(H.advance_entries k(A.lane_store v0)cache q reset head enq Cache Entries).
   + split.
     * move=>NextNone. unfold T.next_cache in NextNone.
       case Hold:(is_zero(Store.acc 5630%num(A.lane_store v0)))in NextNone.
       -- exists(V.view_state v0). split;first exact(V.view_root v0).
          exact(CacheNoCaptureIdleStep.CacheNoCaptureIdleStep.idle_no_capture_next v0(NoTagIdle NextNone)Hold).
       -- unfold T.selected in NextNone. rewrite Select /= in NextNone. discriminate NextNone.
     * apply(entries_advance k(A.lane_store v0)cache q reset head enq Tagged);last exact Enq.
       move=>NoneTag. exact(FetchCacheResponseEnqueueClear.FetchCacheResponseEnqueueClear.idle_no_enqueue v0(NoTagIdle NoneTag)).
Qed.
Theorem entry_request choices initial whole k previous cache relay q p entry:
 joint choices initial whole k previous cache relay q ->q p=Some entry ->
 exists id request,J.request_tag entry=Some(id,request) /\
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id request /\
 H.accepted request.
Proof.
 move=>[Accepted[_ Tagged]]At.
 have[id[request Tag]]:=Tagged p entry At.
 have[Reach Fire]:=H.entry_request_accepted choices initial whole k previous cache relay q p entry id request Accepted At Tag.
 exists id,request. exact(conj Tag(conj Reach Fire)).
Qed.
(* Actual valid ring output supplies its oldest retained packet and an
   accepted original request. Neither nonemptiness nor a tag is supplied by
   the caller, and request PC/NPC remain the real encoded metadata. *)
Theorem actual_input_request choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 is_zero(Store.acc 46570%num(A.lane_store(P.actual choices current)))=false ->
 exists id request,
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id request /\
 H.accepted request /\
 Store.acc 46566%num(A.lane_store(P.actual choices current))=
 C.fit(Fuint 39)(FetchRequestUserOrigin.FetchRequestUserOrigin.pc(T.value(Some(id,request)))) /\
 Store.acc 46564%num(A.lane_store(P.actual choices current))=
 FetchRequestNextPC.FetchRequestNextPC.next_pc(T.value(Some(id,request))).
Proof.
 move=>Init Domain current records Execution Valid.
 have[cache[relay[q Strong]]]:=actual_prefix choices reset_sample initial whole Init Domain current records Execution.
 have PhysicalHistory:=proj1(proj1(proj1 Strong)).
 have[slot[entry[Bound[At[Age[Witness[PC[NPC Word]]]]]]]]:=
 FetchQueuePCPNPCRequestOwner.FetchQueuePCPNPCRequestOwner.actual_input_owner choices(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)cache relay q(P.actual choices current)PhysicalHistory Valid.
 have[id[request[Tag[Reach Fire]]]]:=entry_request choices initial whole(P.cycle choices current)(P.previous choices current)cache relay q slot entry Strong At.
 rewrite Tag in PC.
 rewrite Tag in NPC.
 exists id,request. exact(conj Reach(conj Fire(conj PC NPC))).
Qed.
Print Assumptions actual_input_request.
Print Assumptions actual_prefix.
Print Assumptions entry_request.
End IMFetchNonemptyRequestTags.
