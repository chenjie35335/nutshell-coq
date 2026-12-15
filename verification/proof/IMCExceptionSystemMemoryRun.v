From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTLSUIMCLegalIdleStrictRun IMStrictLinkedCheckerWindow.
From NutProof Require IMCExceptionSystemMemoryFlags IMCExceptionSystemFrontendRun
 IMCExceptionSystemBreakRun IMCExceptionReachedPacket.
Module IMCExceptionSystemMemoryRun.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.
Import IMCExceptionSystemFrontendRun.IMCExceptionSystemFrontendRun.
Import IMCExceptionSystemWinners.IMCExceptionSystemWinners.
Import IMCExceptionReferenceOriginWinning.IMCExceptionReferenceOriginWinning.
Import IMCExceptionReferenceFaultAddress.IMCExceptionReferenceFaultAddress.
Import IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.
Import IMCExceptionSystemPacketHistory.IMCExceptionSystemPacketHistory.
Import IMCExceptionSystemBreakRun.IMCExceptionSystemBreakRun.
Import IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Local Opaque Store.acc TE.vtyp lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Local Notation run := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).
Local Notation adjacent := (link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole).
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.

Lemma key_slot (ex before after:point choices) i :
 adjacent ex before -> adjacent before after -> is_zero (Store.acc (key i) (wires after))=false ->
 Store.acc 8009%num (wires ex)=[::true] /\ Store.acc 7951%num (wires ex)=[::false] /\
 pattern i (Store.acc 7678%num (wires ex)) /\
 exists owner, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token (tokens choices ex)=Some owner.
Proof.
 move=> L0 L1 Key.
 have [Valid _]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw (actual choices after) i Key.
 have [owner [_ [_ [Slot _]]]]:=observed_packet choices initial whole ex before after L0 L1 Valid.
 have [middle _]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L0.
 have [obs [O _]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L1.
 unfold IMCExceptionCursorLedger.IMCExceptionCursorLedger.wires in Key.
 rewrite -O in Key,Valid.
 have Commit:Store.acc 9772%num (lane_store obs)=[::true].
 { rewrite (commit_slot (actual choices ex) middle obs) in Valid |- *.
   exact (IMCExceptionSystemBreakPage.IMCExceptionSystemBreakPage.valid_bit _ Valid). }
 have [Live [Flush _]]:=IMCExceptionSystemSlot.IMCExceptionSystemSlot.slot (actual choices ex) middle obs Commit.
 split; first exact Live. split; first exact Flush.
 split;first exact (committed_pattern (actual choices ex) middle obs i Commit Key).
 exists owner. exact Slot.
Qed.

Lemma selected_slot (ex before after:point choices) i :
 adjacent ex before -> adjacent before after -> selected_fault (wires after) i ->
 Store.acc 8009%num (wires ex)=[::true] /\ Store.acc 7951%num (wires ex)=[::false] /\
 pattern i (Store.acc 7678%num (wires ex)) /\
 exists owner, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token (tokens choices ex)=Some owner.
Proof.
 move=> L0 L1 [Key _]. exact (key_slot ex before after i L0 L1 Key).
Qed.

(* No effective-address or event hypothesis is needed to identify the FU.
   An actual instruction access fault substitutes CSR decode in this slot. *)
Theorem key_unit_or_access ex before after records i :
 run ex records -> adjacent ex before -> adjacent before after ->
 is_zero (Store.acc (key i) (wires after))=false -> memory i ->
 is_zero (Store.acc 41530%num (wires ex))=false \/
 Store.acc 7967%num (wires ex)=from_nat 3 1.
Proof.
 move=> History L0 L1 Selected Mem.
 case Access:(is_zero (Store.acc 41530%num (wires ex)));last by left.
 right.
 have [_ [_ [Match [owner Slot]]]]:=key_slot ex before after i L0 L1 Selected.
 have [id [source [Reached [Capture [Word [[Unit _] Fields]]]]]]:=
   IMCExceptionReachedPacket.IMCExceptionReachedPacket.reached choices samples initial Init ex records owner History Slot.
 destruct Capture as [old [sample [past [origins [v [_ [Same _]]]]]]].
 subst source.
 have NoAccess:=access_at v (actual choices ex) (Fields 14 Logic.eq_refl) Access.
 have Clear:=frontend_clear_at choices samples initial Init Legal id old sample past v Reached NoAccess.
 have [Gate _]:=IMCExceptionSystemCapture.IMCExceptionSystemCapture.gates v Clear.
 have Decoded:=unit_at v i Mem (source_pattern i _ _ Match Word).
 rewrite Gate in Decoded.
 exact (Logic.eq_trans Unit Decoded).
Qed.

Theorem unit_or_access ex before after records i :
 run ex records -> adjacent ex before -> adjacent before after ->
 selected_fault (wires after) i -> memory i ->
 is_zero (Store.acc 41530%num (wires ex))=false \/
 Store.acc 7967%num (wires ex)=from_nat 3 1.
Proof.
 move=> Run L0 L1 [Key _] Mem. exact (key_unit_or_access ex before after records i Run L0 L1 Key Mem).
Qed.

Lemma key_function ex before after records i :
 run ex records -> adjacent ex before -> adjacent before after ->
 is_zero (Store.acc (key i) (wires after))=false -> memory i ->
 Store.acc 7967%num (wires ex)=from_nat 3 1 ->
 Store.acc 7966%num (wires ex)=from_nat 7 (function_code i).
Proof.
 move=> History L0 L1 Key Mem FU.
 have [_ [_ [Match [owner Slot]]]]:=key_slot ex before after i L0 L1 Key.
 have [id [source [_ [Capture [Word [[Unit [Fn _]] _]]]]]]:=
   IMCExceptionReachedPacket.IMCExceptionReachedPacket.reached choices samples initial Init ex records owner History Slot.
 destruct Capture as [old [sample [past [origins [v [_ [Same _]]]]]]].
 subst source.
 have U:=Logic.eq_trans (Logic.eq_sym Unit) FU.
 have Code:=function_at v i Mem (source_pattern i _ _ Match Word) U.
 have Function:Store.acc 7966%num (wires ex)=from_nat 7 (function_code i).
 { rewrite (IMCExceptionSystemOwner.IMCExceptionSystemOwner.port_function (actual choices ex)) in Fn.
   exact (Logic.eq_trans Fn Code). }
 exact Function.
Qed.

(* After identifying FU1 the address equality can be derived separately.
   Neither a WB trap nor the winning guard is assumed on this path. *)
Theorem memory_winner_low ex before after records i :
 run ex records -> adjacent ex before -> adjacent before after ->
 selected_fault (wires after) i -> memory i ->
 Store.acc 7967%num (wires ex)=from_nat 3 1 ->
 (low (width_code i) (Store.acc 44957%num (wires ex))==zeros (width_code i))=false ->
 dut_selected (actual choices ex) (priority_index i) /\ Store.acc 42680%num (wires ex)=[::true].
Proof.
 move=> History L0 L1 Selected Mem FU Failed.
 have [Live [Flush [Match [owner Slot]]]]:=selected_slot ex before after i L0 L1 Selected.
 have Function:=key_function ex before after records i History L0 L1 (proj1 Selected) Mem FU.
 have Idle:=DUTLSUIMCLegalIdleStrictRun.DUTLSUIMCLegalIdleStrictRun.actual_idle
   choices reset_sample initial whole Init Legal ex records History.
 have Actual:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.actual_execution
   choices initial whole ex records History.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace
    MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole
    (cycle choices ex) (previous choices ex) (inputs choices ex) (states choices ex) (actual choices ex)
    (tokens choices ex) (stores choices ex) (entry choices ex) (labels choices ex)
    (cache choices ex) (query choices ex) (output choices ex) Actual.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline
    _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin
    _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have [Fault Win]:=IMCExceptionSystemMemoryFlags.IMCExceptionSystemMemoryFlags.winner_from_low
    (actual choices ex) (tokens choices ex) (stores choices ex) owner i
    Origin Slot Mem Idle Live Flush FU Function Failed.
 split; first exact Win.
 have V:=IMCExceptionFaultOwnerPayload.IMCExceptionFaultOwnerPayload.active_to_live (actual choices ex) Live Flush.
 have [_ [_ [Trap _]]]:=IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.control (actual choices ex).
 by rewrite Fault V in Trap.
Qed.

Theorem memory_winner_live ex before after records i :
 run ex records -> adjacent ex before -> adjacent before after ->
 selected_fault (wires after) i -> memory i ->
 Store.acc 7967%num (wires ex)=from_nat 3 1 ->
 low 39 (Store.acc 43615%num (wires ex))=low 39 (effective (wires after)) ->
 dut_selected (actual choices ex) (priority_index i) /\ Store.acc 42680%num (wires ex)=[::true].
Proof.
 move=>History L0 L1 Selected Mem FU Eq.
 exact(memory_winner_low ex before after records i History L0 L1 Selected Mem FU
   (IMCExceptionSystemMemoryFlags.IMCExceptionSystemMemoryFlags.inner_low
     (actual choices ex) i (wires after) Mem Eq
     (proj1(event_condition_sum (actual choices after) i)(proj2 Selected)))).
Qed.

Theorem memory_winner ex before after records i :
 run ex records -> adjacent ex before -> adjacent before after ->
 selected_fault (wires after) i -> memory i ->
 Store.acc 7967%num (wires ex)=from_nat 3 1 ->
 low 39 (Store.acc 43615%num (wires ex))=low 39 (effective (wires after)) ->
 dut_selected (actual choices ex) (priority_index i).
Proof.
 move=> History L0 L1 Selected Mem FU Eq.
 exact (proj1 (memory_winner_live ex before after records i History L0 L1 Selected Mem FU Eq)).
Qed.
End Run.
Print Assumptions key_unit_or_access.
Print Assumptions key_function.
Print Assumptions unit_or_access.
Print Assumptions memory_winner_low.
Print Assumptions memory_winner_live.
Print Assumptions memory_winner.
End IMCExceptionSystemMemoryRun.
