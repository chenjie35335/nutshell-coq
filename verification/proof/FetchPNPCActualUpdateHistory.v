From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FetchAcceptedPNPCSuccessor FetchSequentialPCStep FetchSequentialPCBindings FetchPCResetStallStep LoadSynchronizedReceiptExecution EXMemoryReportExecutionAncestor DUTFrontendPipelineExecution EXMemoryPendingFlowExecution EXMemoryRequestPipelineTrace.
Module FetchPNPCActualUpdateHistory.









Definition origin:=option(nat*Store.t).
Definition advance k store(old:origin):origin:=
 if is_zero(Store.acc 46594%num store)then
 if is_zero(Store.acc 51626%num store)then old else Some(k,store)else None.
Inductive history choices initial whole:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->origin->Prop:=
| first:forall current records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current= 0 ->history choices initial whole current None
| next:forall before after old,history choices initial whole before old ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 history choices initial whole after(advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))old).
Definition correspondence {choices}(current:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(last:origin):Prop:=
 forall id request,last=Some(id,request) ->
 low 39(Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=NutProof.FetchAcceptedPNPCSuccessor.FetchAcceptedPNPCSuccessor.npc(Store.acc 192%num request).
Definition origin_event choices initial whole id request:Prop:=
 NutProof.DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id request /\
 is_zero(Store.acc 46594%num request)=true /\is_zero(Store.acc 51626%num request)=false.
Lemma npc_width word:size(NutProof.FetchAcceptedPNPCSuccessor.FetchAcceptedPNPCSuccessor.npc word)= 39.
Proof. exact(size_high 39 _). Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem correspondence_history choices initial whole current last:
 history choices initial whole current last ->correspondence current last.
Proof.
 move=>History. induction History as[current records Execution Cycle|before after old History IH Link].
 - move=>id request At;discriminate At.
 - destruct Link as[k older i0 s0 i1 s1 tok stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of]in IH|-*. unfold advance.
   case Reset:(is_zero(Store.acc 46594%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));last by intros;discriminate.
   case Update:(is_zero(Store.acc 51626%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
   + move=>id request At.
     rewrite(FetchPCResetStallStep.FetchPCResetStallStep.stalled choices _ _ _ _ _ _ _ v0 v1 Reset Update).
     exact(IH id request At).
   + move=>id request At. inversion At;subst id request.
     rewrite(FetchPCResetStallStep.FetchPCResetStallStep.two_views choices _ _ _ _ _ _ _ v0 v1)Reset.
     rewrite(FetchSequentialPCStep.FetchSequentialPCStep.mux39 v0 51582%num 51626%num 51576%num 51583%num
       ltac:(apply NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.control_equation_pending;cbn[NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.control_equation_statements List.In];tauto)
       ltac:(apply NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.field_type;cbn[NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.fields List.In];tauto)
       ltac:(apply NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.field_type;cbn[NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.fields List.In];tauto))Update !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(leqnn 39)).
     exact(Logic.eq_sym(NutProof.FetchAcceptedPNPCSuccessor.FetchAcceptedPNPCSuccessor.actual_request_npc v0)).
Qed.
Lemma link_before_reached choices initial whole before after:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 NutProof.DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)).
Proof.
 move=>Link. destruct Link as[k older i0 s0 i1 s1 tok stores entry labels cache query output v0 v1 Actual Prefix Trace].
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Actual.
 exact(EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)).
Qed.
Theorem history_sources choices initial whole current last:
 history choices initial whole current last ->forall id request,last=Some(id,request) ->origin_event choices initial whole id request.
Proof.
 move=>History. induction History as[current records Execution Cycle|before after old History IH Link].
 - intros;discriminate.
 - unfold advance. case Reset:(is_zero(Store.acc 46594%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))));last by intros;discriminate.
   case Update:(is_zero(Store.acc 51626%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))).
   + exact IH.
   + move=>id request At. inversion At;subst id request. exact(conj(link_before_reached _ _ _ _ _ Link)(conj Reset Update)).
Qed.
(* Every actual S prefix obtains its own frontier. This is a simultaneous
   ghost replay of that same prefix; the frontier relation is not assumed. *)
Theorem actual_prefix choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists last,history choices initial whole current last /\correspondence current last /\
 forall id request,last=Some(id,request) ->origin_event choices initial whole id request.
Proof.
 move=>Execution. have History:exists last,history choices initial whole current last.
 { induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past IH Link Eval].
   - exists None. apply(first _ _ _ _[::]);last reflexivity.
     exact(NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first choices initial whole reset_inputs inputs states view Init Eval Prefix Trace).
   - have[last History]:=IH. exists(advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))last).
     exact(next _ _ _ _ _ _ History Link). }
 have[last H]:=History. exists last. exact(conj H(conj(correspondence_history _ _ _ _ _ H)(history_sources _ _ _ _ _ H))).
Qed.
Print Assumptions actual_prefix.
End FetchPNPCActualUpdateHistory.
