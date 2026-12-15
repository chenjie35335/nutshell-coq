From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTLSUIMCLegalIdleStrictRun IMStrictLinkedCheckerWindow.
From NutProof Require IMCExceptionTerminalEvents IMCExceptionAccessTvalRun IMCExceptionPageGates
 IMCExceptionFaultOwnerInverse IMCExceptionSystemCapture IMCExceptionSystemFrontendRun
 IMCExceptionReferenceFaultKey IMCExceptionSystemPacketHistory.
Module IMCExceptionZeroTvalDUT.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionDUTOnly.IMCExceptionDUTOnly.
Import IMCExceptionTerminalEvents.IMCExceptionTerminalEvents.
Import IMCExceptionTerminalOrdinary.IMCExceptionTerminalOrdinary.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.
Import IMCExceptionSystemSlot.IMCExceptionSystemSlot.
Import IMCExceptionSystemPacketHistory.IMCExceptionSystemPacketHistory.
Import IMCExceptionSystemFrontendRun.IMCExceptionSystemFrontendRun.
Local Opaque lo_module_0_stmts Store.acc TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.

(* No prior trap value, no previous RF correspondence and no cause
   agreement are part of the overwrite condition. In particular, the
   compressed breakpoint test observes only the low halfword. *)
Definition zero_row (d r:Store.t) :=
 compressed_row d r \/ source_pattern ECALL (Store.acc 9773%num r) \/
                       source_pattern EBREAK (Store.acc 9773%num r).

Lemma ordinary_rows d r :
 source_pattern ECALL (Store.acc 9773%num r) \/ source_pattern EBREAK (Store.acc 9773%num r) ->
 terminal_ordinary d r.
Proof.
 move=> [Call|Break].
 - exists ECALL. split;first exact Call. move=> Impossible. exact (False_rect _ Impossible).
 - exists EBREAK. split;first exact Break. move=> Impossible. exact (False_rect _ Impossible).
Qed.

(* If there was no instruction access fault, the only compressed row
   left is C.EBREAK. Both ordinary words and that low halfword route to
   the CSR unit in the actual capture that supplied the EX packet. *)
Lemma clear_unit {choices phase previous inputs states}
 (v:edge_view choices phase previous inputs states) (d r:Store.t) :
 packet (lane_store v) d ->
 Store.acc 9773%num r=low 32 (Store.acc 7678%num d) ->
 IMCExceptionSystemCapture.IMCExceptionSystemCapture.frontend_clear v ->
 is_zero (Store.acc 41530%num d)=true ->
 zero_row d r -> Store.acc 7967%num d=from_nat 3 3.
Proof.
 move=> [Word [[Unit _] _]] Code Clear NoAccess Row.
 have Raw:Store.acc 9773%num r=low 32 (Store.acc 3388%num (lane_store v)).
 { by rewrite Code Word fit_uint_low (low_low _ (erefl true:32<=64)). }
 rewrite Unit.
 destruct Row as [[Break|[_ Access]]|[Call|Break]].
 - rewrite Raw (low_low _ (erefl true:16<=32)) in Break.
   exact (proj1 (IMCExceptionBreakOwner.IMCExceptionBreakOwner.capture v Break)).
 - by rewrite NoAccess in Access.
 - change (low 32 (Store.acc 9773%num r)=IMCExceptionSystemClass.IMCExceptionSystemClass.system_instruction false) in Call.
   rewrite Raw (low_low _ (leqnn 32)) in Call.
   have [_ [FU _]]:=IMCExceptionSystemCapture.IMCExceptionSystemCapture.ordinary_capture v false Call Clear.
   by rewrite FU.
 - change (low 32 (Store.acc 9773%num r)=IMCExceptionSystemClass.IMCExceptionSystemClass.system_instruction true) in Break.
   rewrite Raw (low_low _ (leqnn 32)) in Break.
   have [_ [FU _]]:=IMCExceptionSystemCapture.IMCExceptionSystemCapture.ordinary_capture v true Break Clear.
   by rewrite FU.
Qed.

Section Actual.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Hypothesis Init:terminal_init choices samples initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Hypothesis Startup:IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole.
Local Notation run := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).
Local Notation step := (terminal_edge choices samples initial).
Local Notation adjacent := (link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole).

Lemma fired ex before after records :
 run ex records -> step ex before -> step before after ->
 is_zero (Store.acc 9772%num (wires after))=false ->
 zero_row (wires ex) (wires after) ->
 Store.acc 8462%num (wires after)=[::true].
Proof.
 move=> Run [L0 E0] [L1 E1] Valid [Compressed|Ordinary].
 - have [_ [Break|Access]]:=terminal_split _ _ Compressed.
   + exact (proj1 (IMCExceptionTerminalOwner.IMCExceptionTerminalOwner.compressed_event
       choices samples initial Init ex before after L0 L1 Valid Break)).
   + exact (IMCExceptionAccessEvent.IMCExceptionAccessEvent.observed
       choices initial whole ex before after L0 L1 Valid Access).
 - have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run L0 E0.
   have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ WB L1 E1.
   have Machine:=IMCExceptionStatusRun.IMCExceptionStatusRun.reference_machine
     choices samples initial Init Legal Startup after _ Check ltac:(destruct L1;reflexivity).
   exact (proj1 (terminal_events choices samples initial Init Legal Startup ex before after records
     Run L0 L1 Machine Valid (ordinary_rows _ _ Ordinary))).
Qed.

(* Validity identifies the live, unflushed EX slot. It supplies the LSU
   port equation independently of the trap event and its winning cause. *)
Lemma zero_inputs ex before after records :
 run ex records -> adjacent ex before -> adjacent before after ->
 is_zero (Store.acc 9772%num (wires after))=false ->
 zero_row (wires ex) (wires after) ->
 is_zero (Store.acc 43598%num (wires ex))=true /\
 is_zero (Store.acc 43618%num (wires ex))=true.
Proof.
 move=> Run L0 L1 Valid Row.
 have [Instr AccessClear]:=IMCExceptionAccessTvalRun.IMCExceptionAccessTvalRun.active_inputs
   choices samples initial Init ex before after records Run L0 L1 Valid.
 split;last exact (IMCExceptionPageGates.IMCExceptionPageGates.page_gate
    choices reset_sample initial whole Init Legal ex records Run Instr).
 have Idle:=DUTLSUIMCLegalIdleStrictRun.DUTLSUIMCLegalIdleStrictRun.actual_idle
   choices reset_sample initial whole Init Legal ex records Run.
 have [middle [obs [_ O]]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.two_views _ _ _ _ _ _ L0 L1.
 have Commit:=actual_commit (actual choices ex) middle obs ltac:(rewrite O;exact Valid).
 have [Live [Flush [Code _]]]:=slot (actual choices ex) middle obs Commit.
 have Active:=IMCExceptionFaultOwnerPayload.IMCExceptionFaultOwnerPayload.active_to_live
    (actual choices ex) Live Flush.
 have [_ [_ [_ Port]]]:=IMCExceptionFaultOwnerInverse.IMCExceptionFaultOwnerInverse.live_ports
    (actual choices ex) Active.
 case Access:(is_zero (Store.acc 41530%num (wires ex)));last exact (AccessClear Access Idle Port).
 have [owner [_ [_ [Slot _]]]]:=IMCExceptionSystemBreakRun.IMCExceptionSystemBreakRun.observed_packet
    choices initial whole ex before after L0 L1 Valid.
 have [id [source [Reached [Capture Packet]]]]:=IMCExceptionReachedPacket.IMCExceptionReachedPacket.reached
    choices samples initial Init ex records owner Run Slot.
 destruct Capture as [prev [input [st [origins [v [_ [Same _]]]]]]]. subst source.
 have Fields:=proj2 (proj2 Packet).
 have Clear:=frontend_clear_at choices samples initial Init Legal id prev input st v Reached
    (access_at v (actual choices ex) (Fields 14 Logic.eq_refl) Access).
 rewrite O in Code.
 have FU:=clear_unit v (wires ex) (wires after) Packet Code Clear Access Row.
 exact (IMCExceptionAccessNoMis.IMCExceptionAccessNoMis.csr_dispatch (actual choices ex) Idle Port FU).
Qed.

Theorem active ex before after records :
 run ex records -> step ex before -> step before after ->
 0<cycle choices ex -> is_zero (Store.acc 9772%num (wires after))=false ->
 zero_row (wires ex) (wires after) ->
 Store.acc 8462%num (wires after)=[::true] /\
 is_zero (Store.acc 43598%num (wires ex))=true /\
 is_zero (Store.acc 43618%num (wires ex))=true.
Proof.
 move=> Run Step0 Step1 _ Valid Row.
 exact (conj (fired ex before after records Run Step0 Step1 Valid Row)
   (zero_inputs ex before after records Run (proj1 Step0) (proj1 Step1) Valid Row)).
Qed.
End Actual.
End IMCExceptionZeroTvalDUT.
