From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorLedger IMFetchActivePendingHistory IMFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCFNoCaptureSpan IMWeakPCFrontier IMNoExceptionExecutionDomain.
From NutProof Require IMPCJointInvariantDraft.
From NutProof Require IMPCJointHeadInterface.
Module IMPCJointSchema.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Import J.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module Reach:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module Width:=IMWeakPCFrontier.IMWeakPCFrontier.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module PH:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module O:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.

Module Head:=IMPCJointHeadInterface.IMPCJointHeadInterface.
(* These relations index internal proof objects. They are not environment
   predicates or endpoint support assumptions. A concrete actual ledger must
   instantiate them and supply its own actual-step preservation proof. *)
Record provenance:Type:={
 cell_origin:J.cell->J.raw_cause->Prop;
 cell_explains:bits->J.cell->J.raw_cause->Prop;
 pending_origin:J.raw_cause->Prop;
 tail_explains:bits->bits->J.raw_cause->Prop;
 blocked_tail:bits->bits->Prop
}.
Fixpoint cells_from(proof_origin:provenance)(expected:bits)(cells:seq J.cell)(cursor:bits)(debts:seq J.raw_cause):Prop:=match cells with
 |[::]=>low 39 expected=low 39 cursor \/
 (exists cause,List.In cause debts /\~J.raw_compatibility cause /\tail_explains proof_origin expected cursor cause) \/
 blocked_tail proof_origin expected cursor
 |c::rest=>(J.cell_pc c=low 39 expected \/
 (exists cause,List.In cause(J.cell_causes c) /\~J.raw_compatibility cause /\cell_explains proof_origin expected c cause)) /\
 cells_from proof_origin(J.cell_prediction c)rest cursor debts
 end.
Record joint choices initial whole(current:P.point choices)(proof_origin:provenance):Type:={
 expected:bits;
 last_retired:option E.receipt;
 actual_effect_replay:E.replay choices initial whole current expected last_retired;
 expected_reference:E.reference_match choices current expected;
 cache:FetchRequestTagHistory.FetchRequestTagHistory.source;
 relay:FetchRequestTagHistory.FetchRequestTagHistory.source;
 physical_q:FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.queue;
 physical_seed:P.point choices;
 pending:FetchRequestTagHistory.FetchRequestTagHistory.source;
 physical_history:H.history choices initial whole current cache relay physical_q physical_seed pending;
 owners:nat->DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin;
 front_entry:PH.origin;
 front_last:option nat;
 front_origins:nat->O.packet_origin;
 front_items:seq O.packet_origin;
 front_sources:nat->PH.origin;
 frontend_history:G.flow choices initial whole current front_entry front_last front_origins front_items front_sources owners;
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
 captured_pc_chain:is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))=true ->
 cells_from proof_origin expected cells(next_cf_pc cursor)cursor_causes
}.
Theorem head_view choices initial whole current proof_origin(state:joint choices initial whole current proof_origin):
 Head.view choices initial whole current.
Proof.
 refine({|Head.expected:=expected _ _ _ _ _ state;
 Head.last_retired:=last_retired _ _ _ _ _ state;
 Head.actual_effect_replay:=actual_effect_replay _ _ _ _ _ state;
 Head.expected_reference:=expected_reference _ _ _ _ _ state;
 Head.cells:=cells _ _ _ _ _ state;
 Head.writeback_source:=writeback_source _ _ _ _ _ state|}).
 move=>Reset c rest Cells.
 have Chain:=captured_pc_chain _ _ _ _ _ state Reset.
 rewrite Cells /= in Chain. have[First _]:=Chain.
 destruct First as[Good|[cause[Member[Bad Explains]]]];first by left.
 right. exists cause. exact(conj Member Bad).
Qed.
Print Assumptions head_view.
End IMPCJointSchema.
