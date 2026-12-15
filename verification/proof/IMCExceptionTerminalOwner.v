From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTQueueFrontendCapture EXMemoryPendingFlowExecution EXMemoryReportExecutionAncestorFacts
  IMStrictLinkedCheckerWindow ReferenceEventLocalEffects ReferenceMemoryInstructionView.
From NutProof Require IMCExceptionBreakOwner IMCExceptionSystemBreakRun IMCExceptionSystemSlot
 IMCExceptionSystemWinners IMCExceptionReferenceOriginRaw IMCExceptionFaultOwnerWord
 IMCExceptionTrapPCLink IMCExceptionReferenceEvent IMCExceptionCursorLedger IMCExceptionAccessEvent.
Module IMCExceptionTerminalOwner.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionSystemVector.IMCExceptionSystemVector.
Import IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.
Import IMCExceptionSystemSlot.IMCExceptionSystemSlot.
Local Opaque Store.acc TE.vtyp lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.

Lemma from_break {choices phase older inputs states} (v:edge_view choices phase older inputs states) :
 Store.acc 8009%num(lane_store v)=[::true] ->
 Store.acc 7951%num(lane_store v)=[::false] ->
 Store.acc 43311%num(lane_store v)=[::true] ->
 Store.acc 42680%num(lane_store v)=[::true].
Proof.
 move=>Live Flush Flag.
 have Bit:Store.acc 43250%num(lane_store v)=[::true] by rewrite (guard3 v) /high Flag.
 have Fault:=IMCExceptionSystemWinners.IMCExceptionSystemWinners.raise3 v Bit.
 have Valid:=IMCExceptionFaultOwnerPayload.IMCExceptionFaultOwnerPayload.active_to_live v Live Flush.
 have [_ [_ [Trap _]]]:=IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.control v.
 by rewrite Fault Valid in Trap.
Qed.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] (head (LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole) true=Some initial.
Context (ex before after:point choices).
Hypothesis L0:link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole ex before.
Hypothesis L1:link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after.
Hypothesis Valid:is_zero(Store.acc 9772%num(wires after))=false.

(* C.EBREAK really reaches a DUT breakpoint, including when access-fault
   input bits are high.  Its upper half is deliberately unconstrained. *)
Theorem compressed_event :
 low 16(Store.acc 9773%num(wires after))=from_nat 16 36866 ->
 Store.acc 8462%num(wires after)=[::true] /\ Store.acc 42652%num(wires ex)=from_nat 4 3.
Proof.
 move=>Break.
 have [owner [_ [_ [Slot _]]]]:=IMCExceptionSystemBreakRun.IMCExceptionSystemBreakRun.observed_packet
   choices initial whole ex before after L0 L1 Valid.
 have Actual:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_left_execution
    _ choices initial whole ex before L0.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace
    MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole
    (cycle choices ex) (previous choices ex) (inputs choices ex) (states choices ex) (actual choices ex)
    (tokens choices ex) (stores choices ex) (entry choices ex) (labels choices ex)
    (cache choices ex) (query choices ex) (output choices ex) Actual.
 have [middle [obs [_ O]]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.two_views _ _ _ _ _ _ L0 L1.
 have Commit:=actual_commit (actual choices ex) middle obs ltac:(rewrite O;exact Valid).
 have [Live [Flush [Word Delayed]]]:=slot (actual choices ex) middle obs Commit.
 rewrite O in Word,Delayed.
 rewrite /wires Word (low_low _ (Logic.eq_refl true:16<=32)) in Break.
 have [Flag Code]:=IMCExceptionBreakOwner.IMCExceptionBreakOwner.compressed
   _ choices samples initial _ _ _ _ _ _ _ _ _ _ _ (actual choices ex) owner Init Trace Slot
   ltac:(by rewrite Flush) Break.
 exact (conj (Delayed (from_break _ Live Flush Flag)) Code).
Qed.

(* Independent of which of the two causes wins.  Capture history supplies
   the DUT extension and M mode selects the reference's original word. *)
Theorem same_instruction :
 Store.acc 9626%num(wires after)=[::true;true] ->
 is_zero(Store.acc 14810%num(wires after))=false ->
 Store.acc 8454%num(wires after)=Store.acc 8906%num(wires after).
Proof.
 move=>Machine Event.
 have [owner [id [source [_ [_ [Capture [Source _]]]]]]]:=
    IMCExceptionSystemBreakRun.IMCExceptionSystemBreakRun.observed_packet
      choices initial whole ex before after L0 L1 Valid.
 have [fid [front [_ [Observed Front]]]]:=
    DUTQueueFrontendCapture.DUTQueueFrontendCapture.queue_capture_frontend choices id false source Capture.
 destruct Observed as [prev [input [st [tokens0 [v [_ [Same _]]]]]]]. subst front.
 have [middle [obs [_ O]]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.two_views _ _ _ _ _ _ L0 L1.
 have Commit:=actual_commit (actual choices ex) middle obs ltac:(rewrite O;exact Valid).
 have [_ [_ [Word [Issued Raw]]]]:=committed_instruction (actual choices ex) middle obs Commit.
 have Encoding: Store.acc 8454%num(lane_store obs)=zext 32 (Store.acc 9773%num(lane_store obs)).
 { rewrite Raw Issued Word Source Front
      ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent
      ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
      !(low_low _ (leqnn 64)).
   have Packed:=IMCExceptionFaultOwnerWord.IMCExceptionFaultOwnerWord.owner_encoding v.
   cbv zeta in Packed.
   by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Packed. }
 rewrite O in Encoding,Raw.
 have V:=Valid. unfold wires in V,Machine,Event |- *.
 have Enabled:ReferenceEventLocalEffects.ReferenceEventLocalEffects.active (actual choices after)=true
   by rewrite /ReferenceEventLocalEffects.ReferenceEventLocalEffects.active V Event.
 have Unblocked:=IMCExceptionReferenceOriginRaw.IMCExceptionReferenceOriginRaw.machine_unblocked (actual choices after) Machine.
 rewrite (ReferenceEventLocalEffects.ReferenceEventLocalEffects.actual_exception_instruction (actual choices after))
   Enabled (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape (actual choices after)) V Unblocked
   -(@low_as_extract 32 _ Logic.eq_refl) (low_low _ (leqnn 32)) Raw (low_low _ (leqnn 32)) -Raw Encoding.
 symmetry. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width.
 by rewrite size_zext Raw size_low.
Qed.
Theorem same_pc :
 Store.acc 8601%num(wires after)=Store.acc 14718%num(wires after) ->
 (is_zero(Store.acc 14810%num(wires after))=false \/ Store.acc 14718%num(wires after)=zeros 64) ->
 Store.acc 8456%num(wires after)=Store.acc 8909%num(wires after).
Proof.
 move=>PC Event.
 have [middle [obs [_ O]]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.two_views _ _ _ _ _ _ L0 L1.
 have V:=Valid. unfold wires in V,PC,Event |- *. rewrite -O in V,PC,Event |- *.
 have Commit:=actual_commit (actual choices ex) middle obs V.
 have [Capture _]:=committed_instruction (actual choices ex) middle obs Commit.
 rewrite (IMCExceptionFaultOwnerBus.IMCExceptionFaultOwnerBus.event_pc_raw (actual choices ex) middle obs)
    (IMCExceptionFaultOwnerPayload.IMCExceptionFaultOwnerPayload.same_pc (actual choices ex))
    (IMCExceptionTrapPCLink.IMCExceptionTrapPCLink.captured_payload (actual choices ex) middle obs Capture) PC.
 rewrite (IMCExceptionReferenceEvent.IMCExceptionReferenceEvent.event_pc obs)
    /ReferenceEventLocalEffects.ReferenceEventLocalEffects.active V.
 case Active:(is_zero(Store.acc 14810%num(lane_store obs)));last reflexivity.
 destruct Event as[On|Zero];first by rewrite On in Active.
 by rewrite Zero.
Qed.
End Run.
End IMCExceptionTerminalOwner.
