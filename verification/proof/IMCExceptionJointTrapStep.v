From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCJointSchema IMCRedirectCursorStep IMCRedirectLiveStep
 FetchRedirectPipelineCancellation FrontendIMCLegalInstructionDomain.
From NutProof Require IMCExceptionCursorLedger.
Module IMCExceptionJointTrapStep.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.

(* Fields mirror IMCPCJointSchema.joint, with the hardware history of
   IMCExceptionCursorLedger in the replay field. No permission to replace
   the absolute cycle or a nonzero physical bank with a fresh reset. *)
Record joint choices initial whole(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(proof_origin:IMCPCJointSchema.IMCPCJointSchema.provenance):Type:={
 expected:bits;
 last_retired:option IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.receipt;
 actual_effect_replay:IMCExceptionCursorLedger.IMCExceptionCursorLedger.history choices initial whole current expected last_retired;
 expected_reference:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match choices current expected;
 cache:FetchRequestTagHistory.FetchRequestTagHistory.source;
 relay:FetchRequestTagHistory.FetchRequestTagHistory.source;
 physical_q:FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.queue;
 physical_seed:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices;
 pending:FetchRequestTagHistory.FetchRequestTagHistory.source;
 physical_history:IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole current cache relay physical_q physical_seed pending;
 owners:nat->DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin;
 front_entry:DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin;
 front_last:option nat;
 front_origins:nat->DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin;
 front_items:seq DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin;
 front_sources:nat->DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin;
 frontend_history:FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current front_entry front_last front_origins front_items front_sources owners;
 cells:seq cell;
 cursor:cursor_claim;
 live_complete:map(fun c=>Some(capture_id c,capture_store c))cells=
 live_origins choices current front_entry front_items front_sources owners;
 live_sources:forall c,List.In c cells ->source_binding choices initial whole current owners c;
 live_order:StronglySorted(fun a b=>Nat.lt(capture_id a)(capture_id b))cells;
 writeback_source:wb_binding choices current cells;
 execute_source:ex_binding choices current cells;
 cursor_source:cursor_realized choices current physical_q pending cursor;
 cell_causes_actual:forall c,List.In c cells ->forall cause,List.In cause(cell_causes c) ->IMCPCJointSchema.IMCPCJointSchema.cell_origin proof_origin c cause;
 cursor_causes:seq raw_cause;
 cursor_causes_actual:forall cause,List.In cause cursor_causes ->
 IMCPCJointSchema.IMCPCJointSchema.pending_origin proof_origin cause;
 captured_pc_chain:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from proof_origin expected cells(next_cf_pc cursor)cursor_causes
}.
(* Any machine trap's target is the captured target. The reference step
   is a separate local proof obligation at this edge. The caller can use
   trap_step_reference after deriving both zero targets internally. *)
Theorem trap_redirect choices reset_sample initial whole before after records
  provenance next_origin (old:joint choices initial whole before provenance) owner r :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
   1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (cycle choices after))
   1 [::lo_module_0] 0%num [::] (states choices before) (inputs choices after) false=Some (states choices after) ->
 is_zero (Store.acc 1297%num (wires after))=true ->
 is_zero (Store.acc 46594%num (wires before))=true ->
 Store.acc 46584%num (wires before)=[::true] ->
 wb_event before=true -> retire_owner choices before=Some owner -> actual_receipt choices before owner=Some r ->
 reference_match choices after (step choices before after
   (expected _ _ _ _ _ old) (last_retired _ _ _ _ _ old)).1 ->
 exists next:joint choices initial whole after next_origin,
   cells _ _ _ _ _ next=[::] /\ cursor_causes _ _ _ _ _ next=[::] /\
   cursor _ _ _ _ _ next=AwaitInput (low 39 (Store.acc 46586%num (wires before))) /\
   expected _ _ _ _ _ next=low 39 (Store.acc 46586%num (wires before)) /\
   last_retired _ _ _ _ _ next=Some (trap_receipt r) /\
   retired_owner (trap_receipt r)=owner /\ retired_cycle (trap_receipt r)=cycle choices before.
Proof.
 move=>Init Domain Past Link Eval Reset FetchClear Redirect Event Retire Receipt Match.
 have [Advance [Owner [Cycle _]]]:=trap_step choices before after
   (expected _ _ _ _ _ old) (last_retired _ _ _ _ _ old) owner r Reset Event Retire Receipt.
 have Replay:=IMCExceptionCursorLedger.IMCExceptionCursorLedger.more choices initial whole before after
   _ _ records (actual_effect_replay _ _ _ _ _ old) Past Link Eval.
 rewrite Advance in Replay Match.
 have [c1 [r1 [q1 [Physical [Queued [FetchPC Cursor]]]]]]:=
   IMCRedirectCursorStep.IMCRedirectCursorStep.actual_step choices reset_sample initial whole before after records
   (cache _ _ _ _ _ old) (relay _ _ _ _ _ old) (physical_q _ _ _ _ _ old)
   (physical_seed _ _ _ _ _ old) (pending _ _ _ _ _ old)
   Init Domain Past (physical_history _ _ _ _ _ old) Link FetchClear Redirect.
 have [origins1 [sources1 [owners1 [Front Empty]]]]:=
   IMCRedirectLiveStep.IMCRedirectLiveStep.actual_step choices initial whole before after
   (front_entry _ _ _ _ _ old) (front_last _ _ _ _ _ old)
   (front_origins _ _ _ _ _ old) (front_items _ _ _ _ _ old)
   (front_sources _ _ _ _ _ old) (owners _ _ _ _ _ old) (frontend_history _ _ _ _ _ old) Link Eval Redirect.
 have Tokens:EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token (tokens choices after)=None /\
             EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token (tokens choices after)=None.
 { destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache0 query output v0 v1 Actual Prefix Known].
   exact(FetchRedirectPipelineCancellation.FetchRedirectPipelineCancellation.next_slots_empty v0 k tok Redirect). }
 unshelve refine(ex_intro _ {|
   expected:=low 39 (Store.acc 46586%num (wires before)); last_retired:=Some (trap_receipt r);
   actual_effect_replay:=Replay; expected_reference:=Match;
   cache:=c1; relay:=r1; physical_q:=q1; physical_seed:=physical_seed _ _ _ _ _ old;
   pending:=None; physical_history:=Physical; owners:=owners1; front_entry:=None;
   front_last:=front_last _ _ _ _ _ old; front_origins:=origins1; front_items:=[::];
   front_sources:=sources1; frontend_history:=Front; cells:=[::];
   cursor:=AwaitInput (low 39 (Store.acc 46586%num (wires before))); cursor_causes:=[::] |}
     (conj Logic.eq_refl (conj Logic.eq_refl (conj Logic.eq_refl (conj Logic.eq_refl
       (conj Logic.eq_refl (conj Owner Cycle))))))).
 - exact(Logic.eq_sym Empty).
 - by move=>c Member;inversion Member.
 - constructor.
 - by move=>other Slot;rewrite (proj2 Tokens) in Slot.
 - by move=>other Slot;rewrite (proj1 Tokens) in Slot.
 - exact Cursor.
 - by move=>c Member;inversion Member.
 - by move=>cause Member;inversion Member.
 - move=>_. left. cbn[next_cf_pc]. by rewrite !(low_low _ (leqnn 39)).
Qed.
Print Assumptions trap_redirect.
End IMCExceptionJointTrapStep.
