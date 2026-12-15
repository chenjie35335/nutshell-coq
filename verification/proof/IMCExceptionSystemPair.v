From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMStrictLinkedCheckerWindow MscratchPhaseControl.
From NutProof Require IMCExceptionReachedPacket IMCExceptionSystemFrontendRun
 IMCExceptionSystemMemoryRow IMCExceptionSystemBreakRun IMCExceptionStatusRun
 IMCExceptionSystemReference IMCExceptionReferenceOriginWinning.
Module IMCExceptionSystemPair.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionSystemReference.IMCExceptionSystemReference.
Import IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.
Import IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.
Import IMCExceptionSystemOwner.IMCExceptionSystemOwner.
Import IMCExceptionSystemWinners.IMCExceptionSystemWinners.
Import IMCExceptionSystemPacketHistory.IMCExceptionSystemPacketHistory.
Import IMCExceptionReferenceOriginWinning.IMCExceptionReferenceOriginWinning.
Import IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.
Import IMCExceptionSystemSlot.IMCExceptionSystemSlot.
Import IMCExceptionSystemFrontendRun.IMCExceptionSystemFrontendRun.
Local Opaque lo_module_0_stmts TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.

Lemma fixed_word b word : pattern (op b) word -> low 32 word=raw b.
Proof.
 have Keep:=andB1 (low 32 word). rewrite size_low in Keep.
 move=>Match. rewrite -Keep. destruct b;exact Match.
Qed.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Hypothesis Startup:IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole.
Local Notation run := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).
Local Notation adjacent := (link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole).

(* The premise excludes only an incoming access fault on this EX owner.
   A caller can inspect that actual bit and keep an explicit witness when
   it is high. No WB event or matching cause is needed to prove the trap. *)
Theorem ordinary ex before after records b :
 run ex records -> adjacent ex before -> adjacent before after ->
 selected_fault (wires after) (op b) ->
 is_zero(Store.acc 41530%num(wires ex))=true ->
 dut_selected (actual choices ex) (priority_index (op b)) /\
 Store.acc 8462%num(wires after)=[::true].
Proof.
 move=>Run L0 L1 [Key _] NoIAF.
 have [Valid _]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw (actual choices after) (op b) Key.
 have [owner [_ [_ [Slot _]]]]:=IMCExceptionSystemBreakRun.IMCExceptionSystemBreakRun.observed_packet
    choices initial whole ex before after L0 L1 Valid.
 have [id [source [Reached [Capture Packet]]]]:=IMCExceptionReachedPacket.IMCExceptionReachedPacket.reached
    choices samples initial Init ex records owner Run Slot.
 destruct Capture as [older [inputs [states [origins [view [Past [Same Issued]]]]]]].
 subst source.
 have Fields:=call_fields _ _ Packet.
 destruct Packet as [Word [Operand All]].
 have Clear:=frontend_clear_at choices samples initial Init Legal id older inputs states view Reached
    (access_at view (actual choices ex) (All 14 Logic.eq_refl) NoIAF).
 have [middle _]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L0.
 have [obs [O _]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L1.
 unfold wires in Key|-*. rewrite -O in Key,Valid|-*.
 have Commit:Store.acc 9772%num(lane_store obs)=[::true].
 { rewrite (commit_slot (actual choices ex) middle obs) in Valid |- *.
   exact(IMCExceptionSystemBreakPage.IMCExceptionSystemBreakPage.valid_bit _ Valid). }
 have [Live [Flush [_ Delayed]]]:=slot (actual choices ex) middle obs Commit.
 have Match:=committed_pattern (actual choices ex) middle obs (op b) Commit Key.
 have Raw:=fixed_word b _ (source_pattern _ _ _ Match Word).
 have Payload:=IMCExceptionSystemCapture.IMCExceptionSystemCapture.ordinary_capture view b Raw Clear.
 have Reset:is_zero(Store.acc 41544%num(lane_store(actual choices ex)))=true.
 { rewrite (MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal (actual choices ex)).
   rewrite (commit_slot (actual choices ex) middle obs) in Commit. injection Commit as Hot.
   move/andP:Hot=>[_ Step]. move/andP:Step=>[OK _]. exact(proj1(andP OK)). }
 have [Mode _]:=IMCExceptionStatusRun.IMCExceptionStatusRun.current_fixed
   choices samples initial Init Legal Startup ex records Run Reset.
 have [_ [_ [_ [Trap Winner]]]]:=system_owner view (actual choices ex) b Clear Payload Operand
   (fun _=>conj Mode Fields) Live Flush.
 split;last exact(Delayed Trap). destruct b;exact Winner.
Qed.
End Run.
Print Assumptions ordinary.
End IMCExceptionSystemPair.
