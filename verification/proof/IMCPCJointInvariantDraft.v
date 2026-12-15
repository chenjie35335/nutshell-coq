From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorLedger IMCFetchActivePendingHistory IMCFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCCaptureControlFacts IMWeakPCFrontier IMCNoExceptionExecutionDomain.
Module IMCPCJointInvariantDraft.
Inductive stage:=Buffered|Decoder(enqueue:nat)|Execute(owner:nat)|Writeback(owner:nat).
Inductive raw_cause:=
| FinishPrediction(source_id:nat)(source:Store.t)
| ForceUpper(source_id:nat)(source:Store.t)
| Wait2Upper(cursor_id:nat)(cursor:Store.t)(resume_id:nat)(resume:Store.t)
| Wait3Handoff(saved_id:nat)(saved:Store.t)(complete_id:nat)(complete:Store.t).
Definition raw_compatibility(cause:raw_cause):Prop:=
 match cause with
 |FinishPrediction _ source=>low 39(Store.acc 51298%num source)=low 39(LoFirrtl.addB_ext(Store.acc 51299%num source)(IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.instruction_increment(Store.acc 51300%num source)))
 |ForceUpper _ source=>extract 38 3(Store.acc 46564%num source)=extract 38 3(Store.acc 46566%num source)
 |Wait2Upper _ cursor _ resume=>extract 38 3(Store.acc 46566%num resume)=succB(extract 38 3(Store.acc 46566%num cursor))
 |Wait3Handoff _ saved _ complete=>low 39(Store.acc 51286%num saved)=low 39(Store.acc 46564%num complete)
 end.
Definition raw_sources choices initial whole(cause:raw_cause):Prop:=
 match cause with
 |FinishPrediction id source|ForceUpper id source=>DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id source
 |Wait2Upper id source id1 source1|Wait3Handoff id source id1 source1=>
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id source /\DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id1 source1
 end.
Record cell:=CFCell {
 capture_id:nat;
 capture_store:Store.t;
 cell_stage:stage;
 cell_causes:seq raw_cause
}.
Definition cell_pc(c:cell):bits:=low 39(Store.acc 51299%num(capture_store c)).
Definition cell_prediction(c:cell):bits:=low 39(Store.acc 51298%num(capture_store c)).
Definition cell_owner(c:cell):option nat:=match cell_stage c with Execute owner|Writeback owner=>Some owner|_=>None end.
Definition bad_cause(c:cell):Prop:=exists cause,List.In cause(cell_causes c) /\~raw_compatibility cause.
Inductive cursor_claim:=
| AwaitInput(packet_start:bits)
| ExtraCursor(packet_start offset:bits)
| WaitingCursor(saved_pc packet_start:bits)(then_jump:bool)
| OddBlocked(architectural_pc raw_packet_pc:bits).
Definition next_cf_pc(claim:cursor_claim):bits:=match claim with
 |AwaitInput start=>low 39 start
 |ExtraCursor start offset=>cat(low 3 offset)(extract 38 3 start)
 |WaitingCursor pc _ _=>low 39 pc
 |OddBlocked architectural _=>low 39 architectural
 end.
Definition cursor_realized choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)q pending(claim:cursor_claim):Prop:=
 let store:=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)in
 let packet_chain start:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from start(IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices current q++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources pending)
 (low 39(Store.acc 51583%num store))in
 match claim with
 |AwaitInput start=>Store.acc 51294%num store=from_nat 2 0 /\packet_chain start
 |ExtraCursor start offset=>Store.acc 51294%num store=from_nat 2 1 /\Store.acc 51292%num store=low 3 offset /\packet_chain start
 |WaitingCursor pc start then_jump=>Store.acc 51294%num store=from_nat 2(if then_jump then 3 else 2) /\
 low 39(Store.acc 51288%num store)=low 39 pc /\packet_chain start
 |OddBlocked _ raw=>Store.acc 51294%num store=from_nat 2 0 /\Store.acc 46570%num store=[::true] /\
 lsb(Store.acc 46566%num store)=true /\low 39(Store.acc 46566%num store)=low 39 raw
 end.
(* This construction draft still owes the inductive causal-birth/transport
   proof for cell_causes. A reached raw source alone is not sufficient to
   discharge that proof. No consumer theorem is derived from this record.
   An old wrong prediction may remain speculative. It must carry its actual
   raw source; it is not silently ruled out by a global NoDebt condition. *)
Fixpoint cells_from(expected:bits)(cells:seq cell)(cursor:bits):Prop:=match cells with
 |[::]=>low 39 expected=low 39 cursor
 |c::rest=>(cell_pc c=low 39 expected \/bad_cause c) /\cells_from(cell_prediction c)rest cursor
 end.
Definition source_binding choices initial whole current(owners:nat->DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin)(c:cell):Prop:=
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole(capture_id c)(capture_store c) /\IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(capture_store c) /\
 Nat.lt(capture_id c)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current) /\
 (forall owner,cell_owner c=Some owner ->owners owner=Some(capture_id c,capture_store c)) /\
 (forall cause,List.In cause(cell_causes c) ->raw_sources choices initial whole cause).
Definition wb_binding choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(cells:seq cell):Prop:=
 forall owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 exists c rest,cells=c::rest /\cell_stage c=Writeback owner /\
 low 39(Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=cell_pc c.
Definition ex_binding choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(cells:seq cell):Prop:=
 forall owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 exists c,List.In c cells /\cell_stage c=Execute owner /\
 low 39(Store.acc 7676%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=cell_pc c.
(* Next-edge demand, not every dormant WB, is the consumer needed by a real
   observed endpoint. This avoids cutting terminal or canceled bad paths. *)
Definition wb_observed choices initial whole(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)owner:Prop:=
 exists after records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole after records /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole current after /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=Some owner /\is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true.
Definition decoder_origin(sources:nat->DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin)(item:DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin):DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin:=
 match item with DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared=>None|DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket enqueue _ _=>sources enqueue end.
Definition slot_origins(owners:nat->DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin)(token:option nat):seq DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin:=
 match token with None=>[::]|Some owner=>[::owners owner]end.
Definition buffered_origins(entry:DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin):seq DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin:=
 match entry with None=>[::]|Some _=>[::entry]end.
Definition live_origins choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)entry items sources owners:seq DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin:=
 slot_origins owners(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current))++
 slot_origins owners(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current))++
 map(decoder_origin sources)items++buffered_origins entry.
(* DRAFT CONSTRUCTION TARGET. No endpoint assumes this record. The live-list
   update proof and causal-source validity are still explicit open work. *)
Record joint choices initial whole(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Type:={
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
 captured_pc_chain:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 cells_from expected cells(next_cf_pc cursor)
}.
(* Semantic components are class-specific goals over actual LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next. They
   are not installed as environment support or left as one frontier callback. *)
Definition actual_step_context choices initial whole before after records:Prop:=
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial whole /\LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after /\
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after).
Inductive capture_case:=IdleFinish|ExtraFinish|OffsetTwoForce|OffsetTwoRetained|WaitingTwo|WaitingThree|NoCapture|ResetCancel|RedirectCancel.
Definition capture_case_guard(kind:capture_case)(store:Store.t):Prop:=
 match kind with
 |IdleFinish=>IMCCaptureControlFacts.IMCCaptureControlFacts.capturing store /\Store.acc 51294%num store=from_nat 2 0
 |ExtraFinish=>IMCCaptureControlFacts.IMCCaptureControlFacts.capturing store /\Store.acc 51294%num store=from_nat 2 1
 |OffsetTwoForce=>IMCCaptureControlFacts.IMCCaptureControlFacts.capturing store /\Store.acc 51406%num store=from_nat 3 2 /\nth false(Store.acc 46500%num store)1=false /\(extract 2 0(Store.acc 46564%num store)==from_nat 3 4)=true
 |OffsetTwoRetained=>IMCCaptureControlFacts.IMCCaptureControlFacts.capturing store /\Store.acc 51406%num store=from_nat 3 2 /\nth false(Store.acc 46500%num store)1=false /\(extract 2 0(Store.acc 46564%num store)==from_nat 3 4)=false
 |WaitingTwo=>IMCCaptureControlFacts.IMCCaptureControlFacts.capturing store /\Store.acc 51294%num store=from_nat 2 2
 |WaitingThree=>IMCCaptureControlFacts.IMCCaptureControlFacts.capturing store /\Store.acc 51294%num store=from_nat 2 3
 |NoCapture=>~IMCCaptureControlFacts.IMCCaptureControlFacts.capturing store
 |ResetCancel=>is_zero(Store.acc 1297%num store)=false
 |RedirectCancel=>is_zero(Store.acc 46584%num store)=false
 end.
(* A raw compatibility check is not a Scope here. Its eventual observed-only
   boundary must use the actual owner/capture provenance, and has no clause
   comparing final DUT and reference PC outputs. *)
Definition observed_raw_compatibility choices initial whole current(c:cell):Prop:=
 forall owner,cell_owner c=Some owner ->wb_observed choices initial whole current owner ->
 forall cause,List.In cause(cell_causes c) ->raw_compatibility cause.
End IMCPCJointInvariantDraft.
