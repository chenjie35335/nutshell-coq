From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FetchQueuePCPNPCRequestOwner FetchRequestUserOrigin FetchRequestNextPC IMCFetchAcceptedQueueHistory IMCFetchRequestDirect FetchCacheResponseEnqueueClear CacheNoCaptureIdleStep CacheFakeProtocolBindings CacheFakeProtocolInitialization FetchQueuePNPCJointHistory FetchRequestTagReachedPrefix FetchRequestTagHistory FetchRequestQueueJointHistory FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptExecution ActualFlatEdgeView ActualRegisterLane.
Module IMCFetchNonemptyRequestTags.
Definition idle_previous previous:Prop:=exists root,LoCircuit.LoCircuit.state_at[::]previous=Some root /\Store.acc 5591%num(LoCircuit.LoCircuit.next_registers root)=zeros 3.
Definition entries_tagged(q:FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.queue):Prop:=forall p entry,q p=Some entry ->exists id request,FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.request_tag entry=Some(id,request).
Definition joint choices initial whole k previous cache relay q:Prop:=
 IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.joint choices initial whole k previous cache relay q /\(cache=None ->idle_previous previous) /\entries_tagged q.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma idle_current{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 idle_previous previous ->Store.acc 5591%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3.
Proof.
 move=>[root[Root Idle]].
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 5591%num 3 158%num CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_prefix CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_suffix root Root CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_split CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_after CacheFakeProtocolInitialization.CacheFakeProtocolInitialization.state_pending_frame.
 by rewrite Carry Idle.
Qed.
Lemma entries_advance k store cache q reset head enq:
 entries_tagged q ->(cache=None ->is_zero(Store.acc 48096%num store)=true) ->
 Store.acc 48096%num store=[::enq] ->
 entries_tagged(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.update q reset head enq(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.Entry k store cache)).
Proof.
 move=>Old Empty Enq p entry At. unfold FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.update in At. destruct reset;first discriminate At.
 case Fresh:(enq&&(p==head))in At.
 - inversion At;subst entry. destruct cache as[[id request]|]eqn:Cache.
   + by exists id,request.
   + have Clear:=Empty Logic.eq_refl. rewrite Enq in Clear.
     destruct enq;[discriminate Clear|discriminate Fresh].
 - exact(Old p entry At).
Qed.
Theorem actual_prefix choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists cache relay q,joint choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)cache relay q.
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - exists None,None,FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.cleared. split.
   + split.
     * split;first exact(FetchQueuePNPCJointHistory.FetchQueuePNPCJointHistory.initialized choices reset_inputs initial Init).
       split;first exact I. split;first exact I. move=>p entry At. discriminate At.
     * split;first exact I. move=>p entry At. discriminate At.
   + split.
     * move=>_. have[root[Root[_ Next]]]:=CacheFakeProtocolInitialization.CacheFakeProtocolInitialization.state_initial_zero choices reset_inputs initial Init.
       exists root. exact(conj Root Next).
     * move=>p entry At. discriminate At.
 - destruct IH as[cache[relay[q[[History[Cache Entries]][Empty Tagged]]]]].
   have Reached:=IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.current_reached choices initial whole before records Past.
   have Select:=IMCFetchRequestDirect.IMCFetchRequestDirect.actual_direct choices reset_sample initial whole Initialize Domain before records Past.
   have Accepted:=IMCFetchRequestDirect.IMCFetchRequestDirect.actual_cache_capture_accepted choices reset_sample initial whole Initialize Domain before records Past.
   destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels credit query output v0 v1 Actual Prefix Trace1].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in History,Reached,Select,Accepted,Empty|-*.
   have NoTagIdle:cache=None ->Store.acc 5591%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=zeros 3.
   { move=>NoneTag. exact(idle_current v0(Empty NoneTag)). }
   destruct History as[PhysicalHistory[ReachCache[ReachRelay ReachEntries]]].
   have[head[enq[reset[_[_[Enq[_ NextPhysical]]]]]]]:=FetchQueuePNPCJointHistory.FetchQueuePNPCJointHistory.actual_step choices k older i0 s0 cache relay q v0 PhysicalHistory.
   have[NextCache NextRelay]:=FetchRequestTagReachedPrefix.FetchRequestTagReachedPrefix.tags_advance choices initial whole k(ActualRegisterLane.ActualRegisterLane.lane_store v0)cache relay Reached ReachCache ReachRelay.
   have NextReachedEntries:=FetchRequestTagReachedPrefix.FetchRequestTagReachedPrefix.entries_advance choices initial whole k(ActualRegisterLane.ActualRegisterLane.lane_store v0)cache q reset head enq Reached ReachCache ReachEntries.
   exists(FetchRequestTagHistory.FetchRequestTagHistory.next_cache k(ActualRegisterLane.ActualRegisterLane.lane_store v0)cache relay),(FetchRequestTagHistory.FetchRequestTagHistory.next_relay k(ActualRegisterLane.ActualRegisterLane.lane_store v0)relay),
    (FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.update q reset head enq(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.Entry k(ActualRegisterLane.ActualRegisterLane.lane_store v0)cache)).
   split.
   + split.
     * exact(conj NextPhysical(conj NextCache(conj NextRelay NextReachedEntries))).
     * split.
       -- exact(IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.advance_cache k(ActualRegisterLane.ActualRegisterLane.lane_store v0)cache relay Cache Select Accepted).
       -- exact(IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.advance_entries k(ActualRegisterLane.ActualRegisterLane.lane_store v0)cache q reset head enq Cache Entries).
   + split.
     * move=>NextNone. unfold FetchRequestTagHistory.FetchRequestTagHistory.next_cache in NextNone.
       case Hold:(is_zero(Store.acc 5630%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)))in NextNone.
       -- exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
          exact(CacheNoCaptureIdleStep.CacheNoCaptureIdleStep.idle_no_capture_next v0(NoTagIdle NextNone)Hold).
       -- unfold FetchRequestTagHistory.FetchRequestTagHistory.selected in NextNone. rewrite Select /= in NextNone. discriminate NextNone.
     * apply(entries_advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)cache q reset head enq Tagged);last exact Enq.
       move=>NoneTag. exact(FetchCacheResponseEnqueueClear.FetchCacheResponseEnqueueClear.idle_no_enqueue v0(NoTagIdle NoneTag)).
Qed.
Theorem entry_request choices initial whole k previous cache relay q p entry:
 joint choices initial whole k previous cache relay q ->q p=Some entry ->
 exists id request,FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.request_tag entry=Some(id,request) /\
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id request /\
 IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted request.
Proof.
 move=>[Accepted[_ Tagged]]At.
 have[id[request Tag]]:=Tagged p entry At.
 have[Reach Fire]:=IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.entry_request_accepted choices initial whole k previous cache relay q p entry id request Accepted At Tag.
 exists id,request. exact(conj Tag(conj Reach Fire)).
Qed.
(* Actual valid ring output supplies its oldest retained packet and an
   accepted original request. Neither nonemptiness nor a tag is supplied by
   the caller, and request PC/NPC remain the real encoded metadata. *)
Theorem actual_input_request choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 exists id request,
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id request /\
 IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted request /\
 Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=
 LoCircuit.LoCircuit.fit(Fuint 39)(FetchRequestUserOrigin.FetchRequestUserOrigin.pc(FetchRequestTagHistory.FetchRequestTagHistory.value(Some(id,request)))) /\
 Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=
 FetchRequestNextPC.FetchRequestNextPC.next_pc(FetchRequestTagHistory.FetchRequestTagHistory.value(Some(id,request))).
Proof.
 move=>Init Domain current records Execution Valid.
 have[cache[relay[q Strong]]]:=actual_prefix choices reset_sample initial whole Init Domain current records Execution.
 have PhysicalHistory:=proj1(proj1(proj1 Strong)).
 have[slot[entry[Bound[At[Age[Witness[PC[NPC Word]]]]]]]]:=
 FetchQueuePCPNPCRequestOwner.FetchQueuePCPNPCRequestOwner.actual_input_owner choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)cache relay q(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)PhysicalHistory Valid.
 have[id[request[Tag[Reach Fire]]]]:=entry_request choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)cache relay q slot entry Strong At.
 rewrite Tag in PC.
 rewrite Tag in NPC.
 exists id,request. exact(conj Reach(conj Fire(conj PC NPC))).
Qed.
End IMCFetchNonemptyRequestTags.
