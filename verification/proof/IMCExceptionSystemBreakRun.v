From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IMStrictLinkedCheckerWindow EXMemoryReportExecutionAncestorFacts EXMemoryPendingFlowExecution
 EXMemoryRequestPipelineTrace EXMemoryRequestPipelineOwner EXTokenHistoryValidity.
From NutProof Require IMCExceptionSystemSlot IMCExceptionSystemPacketHistory
 IMCExceptionSystemBreakPage IMCExceptionOwnerDecision.
Module IMCExceptionSystemBreakRun.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionSystemWinners.IMCExceptionSystemWinners.
Import IMCExceptionSystemSlot.IMCExceptionSystemSlot.
Import IMCExceptionSystemPacketHistory.IMCExceptionSystemPacketHistory.
Import IMCExceptionSystemBreakPage.IMCExceptionSystemBreakPage.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.
Import IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.
Local Opaque Store.acc TE.vtyp.

Section Links.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (initial:LoCircuit.LoCircuit.circuit_state) (whole:seq (seq (VarOrder.T*bits))).
Local Notation adjacent := (link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole).

(* The left link contains the EX history. The observed checker slot
   identifies the occupied EX token even if its WB event was not supplied. *)
Theorem observed_packet (ex before after:point choices) :
 adjacent ex before -> adjacent before after ->
 is_zero (Store.acc 9772%num (lane_store (actual choices after)))=false ->
 exists owner id source, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token (tokens choices ex)=Some owner /\
 id<owner /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id false source /\
 packet source (lane_store (actual choices ex)).
Proof.
 move=> L0 L1 Valid.
 have [middle _]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L0.
 have [obs [O _]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L1.
 rewrite -O in Valid.
 have Commit:Store.acc 9772%num (lane_store obs)=[::true].
 { rewrite (commit_slot (actual choices ex) middle obs) in Valid |- *. exact (valid_bit _ Valid). }
 have [Live _]:=slot (actual choices ex) middle obs Commit.
 have Actual:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_left_execution
    _ choices initial whole ex before L0.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace
    MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole
    (cycle choices ex) (previous choices ex) (inputs choices ex) (states choices ex) (actual choices ex)
    (tokens choices ex) (stores choices ex) (entry choices ex) (labels choices ex)
    (cache choices ex) (query choices ex) (output choices ex) Actual.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline
    _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin
    _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have [Occupied _]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity
    choices (cycle choices ex) (states choices ex) (tokens choices ex)
    (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ Origin)
    _ (view_root (actual choices ex)).
 rewrite /EXWBCheckerTokenStep.EXWBCheckerTokenStep.active Live in Occupied.
 case Slot:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token (tokens choices ex))=>[owner|] in Occupied;
    last discriminate Occupied.
 have [id [source Rest]]:=same_capture (actual choices ex) (tokens choices ex) (stores choices ex) owner Origin Slot.
 exists owner,id,source. exact (conj Slot Rest).
Qed.

Theorem ordinary_breakpoint (ex before after:point choices) :
 adjacent ex before -> adjacent before after ->
 selected_fault (lane_store (actual choices after)) EBREAK -> dut_selected (actual choices ex) 13 ->
 is_zero (Store.acc 43130%num (lane_store (actual choices ex)))=true.
Proof.
 move=> L0 L1 [Key _] [Won _].
 have [Valid _]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw (actual choices after) EBREAK Key.
 have [owner [id [source [_ [_ [Capture Packet]]]]]]:=observed_packet ex before after L0 L1 Valid.
 have [Word [[_ [_ Operand]] Fields]]:=Packet.
 destruct Capture as [old [input [past [origins [v [_ [Same _]]]]]]].
 subst source.
 have [middle _]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L0.
 have [obs [O _]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L1.
 rewrite -O in Key.
 exact (proj2 (matched_breakpoint v (actual choices ex) middle obs Key Won Word Operand
   (Fields 12 Logic.eq_refl) (Fields 3 Logic.eq_refl))).
Qed.
End Links.
Print Assumptions observed_packet.
Print Assumptions ordinary_breakpoint.
End IMCExceptionSystemBreakRun.
