From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMStrictLinkedCheckerWindow DUTLSUIMCLegalIdleStrictRun
 IMCPCExpectedCursorQuietStep DUTPMPIMCLegalStrictRun.
From NutProof Require IMCExceptionFaultAddressPair IMCExceptionSystemPair
 IMCExceptionSystemMemoryRun IMCExceptionJointIteration IMCExceptionAccessEvent.
Module IMCExceptionTenWinner.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.
Import IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.
Import IMCExceptionSystemWinners.IMCExceptionSystemWinners.
Import IMCExceptionReferenceOriginWinning.IMCExceptionReferenceOriginWinning.
Import IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.
Import IMCExceptionSystemSlot.IMCExceptionSystemSlot.
Import IMCExceptionJointIteration.IMCExceptionJointIteration.
Import IMCExceptionSystemMemoryRun.IMCExceptionSystemMemoryRun.
Local Opaque lo_module_0_stmts TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.

Lemma memory_source {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) i :
 memory i -> is_zero(Store.acc (key i)(lane_store view))=false ->
 IMCExceptionFaultAddressRF.IMCExceptionFaultAddressRF.memory_pattern(lane_store view).
Proof.
 move=>Memory Active.
 have [Valid _]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw view i Active.
 have Pattern:=IMCExceptionReferenceFaultPattern.IMCExceptionReferenceFaultPattern.selected view i Valid Active.
 destruct i;cbn[memory] in Memory;try contradiction;first [exact(or_introl Pattern)|exact(or_intror Pattern)].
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
Local Notation step := (edge choices samples initial).

(* No incoming WB event is assumed. First derive the FU class from the
   captured decoder row, then use the old RF correspondence to identify
   the actual address, then derive the DUT alignment fault and priority. *)
Lemma address ex before after records i :
 run ex records -> step ex before -> step before after -> invariant choices initial whole before ->
 memory i -> is_zero(Store.acc (key i)(wires after))=false ->
 Store.acc 7967%num(wires ex)=from_nat 3 1 ->
 low 39(Store.acc 43615%num(wires ex))=
 low 39(IMCExceptionReferenceFaultAddress.IMCExceptionReferenceFaultAddress.effective(wires after)).
Proof.
 move=>Run [L0 E0] [L1 E1] [state [events [WB _]]] Mem Active FU.
 have Past:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run L0 E0.
 have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Past L1 E1.
 have [Valid _]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw (actual choices after) i Active.
 have [owner Slot]:exists owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (tokens choices after)=Some owner.
 { case Token:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (tokens choices after))=>[owner|];first by exists owner.
   have Empty:=IMCPCExpectedCursorQuietStep.IMCPCExpectedCursorQuietStep.checker_empty_valid_zero
     choices initial whole after _ Check Token.
   by rewrite Valid in Empty. }
 have [earlier Ledger]:=DUTPMPIMCLegalStrictRun.DUTPMPIMCLegalStrictRun.strict_ledger choices initial whole ex records Run.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices (cycle choices ex)
     (states choices ex) (tokens choices ex) (stores choices ex) earlier Ledger.
 have Idle:=DUTLSUIMCLegalIdleStrictRun.DUTLSUIMCLegalIdleStrictRun.actual_idle
     choices reset_sample initial whole Init Legal ex records Run.
 exact(IMCExceptionFaultAddressPair.IMCExceptionFaultAddressPair.address choices initial whole ex before after
   events owner L0 L1 E1 Origin WB (IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.bank _ _ _ _ state)
   Slot Idle i Active FU (memory_source (actual choices after) i Mem Active)).
Qed.

Theorem agree_or_access ex before after records i :
 run ex records -> step ex before -> step before after -> invariant choices initial whole before ->
 selected_fault (wires after) i ->
 is_zero(Store.acc 41530%num(wires ex))=false \/
 (dut_selected (actual choices ex) (priority_index i) /\ Store.acc 8462%num(wires after)=[::true]).
Proof.
 move=>Run [L0 E0] [L1 E1] Prior Row.
 have Case:memory i \/ exists b,i=IMCExceptionSystemReference.IMCExceptionSystemReference.op b.
 { destruct i;try exact(or_introl I).
   - right. by exists false.
   - right. by exists true. }
 destruct Case as [Mem|[b Same]].
 - have [Access|FU]:=unit_or_access choices samples initial Init Legal ex before after records i Run L0 L1 Row Mem;
     first by left.
   have Sum:=address ex before after records i Run (conj L0 E0)(conj L1 E1) Prior Mem (proj1 Row) FU.
   have [Selected Trap]:=memory_winner_live choices samples initial Init Legal ex before after records i
     Run L0 L1 Row Mem FU Sum.
   right. split;first exact Selected.
   have [Valid _]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw (actual choices after) i (proj1 Row).
   have [middle _]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L0.
   have [obs [O _]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L1.
   unfold wires. rewrite -O in Valid|-*.
   have Commit:Store.acc 9772%num(lane_store obs)=[::true].
   { rewrite (commit_slot (actual choices ex) middle obs) in Valid |- *.
     exact(IMCExceptionSystemBreakPage.IMCExceptionSystemBreakPage.valid_bit _ Valid). }
   have [_ [_ [_ Delayed]]]:=slot (actual choices ex) middle obs Commit. exact(Delayed Trap).
 - subst i. case Access:(is_zero(Store.acc 41530%num(wires ex)));last by left.
   right. exact(IMCExceptionSystemPair.IMCExceptionSystemPair.ordinary choices samples initial Init Legal Startup
     ex before after records b Run L0 L1 Row Access).
Qed.
Theorem event ex before after records i :
 run ex records -> step ex before -> step before after -> invariant choices initial whole before ->
 selected_fault (wires after) i ->
 Store.acc 8462%num(wires after)=[::true].
Proof.
 move=>Run E0 E1 Prior Row.
 have [Access|[_ Event]]:=agree_or_access ex before after records i Run E0 E1 Prior Row;last exact Event.
 have [Valid _]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw (actual choices after) i (proj1 Row).
 exact(IMCExceptionAccessEvent.IMCExceptionAccessEvent.observed choices initial whole ex before after
    (proj1 E0) (proj1 E1) Valid Access).
Qed.
End Run.
End IMCExceptionTenWinner.
