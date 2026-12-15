From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorLedger IMCFetchActivePendingHistory IMCFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCCaptureControlFacts IMWeakPCFrontier IMCNoExceptionExecutionDomain.
From NutProof Require IMCPCJointInvariantDraft.
From NutProof Require IMCPCJointHeadInterface.
Module IMCPCJointSchema.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

(* These relations index internal proof objects. They are not environment
   predicates or endpoint support assumptions. A concrete actual ledger must
   instantiate them and supply its own actual-step preservation proof. *)
Record provenance:Type:={
 cell_origin:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_cause->Prop;
 cell_explains:bits->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_cause->Prop;
 pending_origin:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_cause->Prop;
 tail_explains:bits->bits->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_cause->Prop;
 blocked_tail:bits->bits->Prop
}.
Fixpoint cells_from(proof_origin:provenance)(expected:bits)(cells:seq IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell)(cursor:bits)(debts:seq IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_cause):Prop:=match cells with
 |[::]=>low 39 expected=low 39 cursor \/
 (exists cause,List.In cause debts /\~IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility cause /\tail_explains proof_origin expected cursor cause) \/
 blocked_tail proof_origin expected cursor
 |c::rest=>(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39 expected \/
 (exists cause,List.In cause(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c) /\~IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility cause /\cell_explains proof_origin expected c cause)) /\
 cells_from proof_origin(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction c)rest cursor debts
 end.
Record joint choices initial whole(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(proof_origin:provenance):Type:={
 expected:bits;
 last_retired:option IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.receipt;
 actual_effect_replay:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.replay choices initial whole current expected last_retired;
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
 cell_causes_actual:forall c,List.In c cells ->forall cause,List.In cause(cell_causes c) ->cell_origin proof_origin c cause;
 cursor_causes:seq raw_cause;
 cursor_causes_actual:forall cause,List.In cause cursor_causes ->
 pending_origin proof_origin cause;
 captured_pc_chain:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 cells_from proof_origin expected cells(next_cf_pc cursor)cursor_causes
}.
Theorem head_view choices initial whole current proof_origin(state:joint choices initial whole current proof_origin):
 IMCPCJointHeadInterface.IMCPCJointHeadInterface.view choices initial whole current.
Proof.
 refine({|IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected:=expected _ _ _ _ _ state;
 IMCPCJointHeadInterface.IMCPCJointHeadInterface.last_retired:=last_retired _ _ _ _ _ state;
 IMCPCJointHeadInterface.IMCPCJointHeadInterface.actual_effect_replay:=actual_effect_replay _ _ _ _ _ state;
 IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected_reference:=expected_reference _ _ _ _ _ state;
 IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells:=cells _ _ _ _ _ state;
 IMCPCJointHeadInterface.IMCPCJointHeadInterface.writeback_source:=writeback_source _ _ _ _ _ state|}).
 move=>Reset c rest Cells.
 have Chain:=captured_pc_chain _ _ _ _ _ state Reset.
 rewrite Cells /= in Chain. have[First _]:=Chain.
 destruct First as[Good|[cause[Member[Bad Explains]]]];first by left.
 right. exists cause. exact(conj Member Bad).
Qed.
Print Assumptions head_view.
End IMCPCJointSchema.
