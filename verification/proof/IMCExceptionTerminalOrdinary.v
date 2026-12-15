From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionSystemPair IMCExceptionAccessEvent IMCExceptionSystemMemoryRun
 IMCExceptionReferenceFaultKey IMCExceptionCursorLedger.
Module IMCExceptionTerminalOrdinary.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.
Import IMCExceptionReferenceFaultAddress.IMCExceptionReferenceFaultAddress.
Import IMCExceptionReferenceOriginRows.IMCExceptionReferenceOriginRows.
Import IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.
Import IMCExceptionSystemMemoryRun.IMCExceptionSystemMemoryRun.
Import IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.
Import IMCExceptionSystemSlot.IMCExceptionSystemSlot.
Local Opaque lo_module_0_stmts TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.

(* Unrelated old register values need no correspondence for the terminal
   event tests. On a memory row the reference sum must fail alignment,
   and the DUT has either an incoming access fault or a misaligned LSU
   address. The two addresses can be entirely different. *)
Definition terminal_ordinary (d r:Store.t) :=
 exists i, IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.source_pattern i (Store.acc 9773%num r) /\
  (memory i -> sum_condition i r /\
    (is_zero(Store.acc 41530%num d)=false \/
     (low (width_code i) (Store.acc 44957%num d)==zeros (width_code i))=false)).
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

Theorem terminal_decision ex before after records :
 run ex records -> adjacent ex before -> adjacent before after ->
 Store.acc 9626%num(wires after)=[::true;true] ->
 is_zero(Store.acc 9772%num(wires after))=false ->
 terminal_ordinary (wires ex) (wires after) ->
 Store.acc 8462%num(wires after)=[::true] /\ Store.acc 14810%num(wires after)=[::true] /\
 (is_zero(Store.acc 41530%num(wires ex))=true ->
  exists i,selected_fault (wires after) i /\
   IMCExceptionSystemWinners.IMCExceptionSystemWinners.dut_selected (actual choices ex)
     (IMCExceptionReferenceOriginWinning.IMCExceptionReferenceOriginWinning.priority_index i)).
Proof.
 move=>Run L0 L1 Mode Valid [i [Pattern Inputs]].
 have Key:=IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.active
   (actual choices after) i Mode Valid Pattern.
 have Sum:sum_condition i (wires after).
 { destruct i;try exact(proj1(Inputs I));[exact Mode|exact I]. }
 have Condition:=proj2(event_condition_sum (actual choices after) i) Sum.
 have Row:selected_fault (wires after) i:=conj Key Condition.
 have Raised:=owner_raises (actual choices after) i Valid Key Condition.
 case High:(is_zero(Store.acc 41530%num(wires ex)));last first.
 { split;first exact(IMCExceptionAccessEvent.IMCExceptionAccessEvent.observed
      choices initial whole ex before after L0 L1 Valid High).
   split;first exact Raised. by move=>Bad;discriminate Bad. }
 have Case:memory i \/ exists b,i=IMCExceptionSystemReference.IMCExceptionSystemReference.op b.
 { destruct i;try exact(or_introl I).
   - right. by exists false.
   - right. by exists true. }
 destruct Case as [Mem|[b Same]];last first.
 { subst i. have [Chosen Fired]:=IMCExceptionSystemPair.IMCExceptionSystemPair.ordinary
     choices samples initial Init Legal Startup ex before after records b Run L0 L1 Row High.
   split;first exact Fired. split;first exact Raised.
   move=>_. exists (IMCExceptionSystemReference.IMCExceptionSystemReference.op b).
   exact(conj Row Chosen). }
 have [_ [Contradiction|Failed]]:=Inputs Mem;first by rewrite High in Contradiction.
 have [Contradiction|FU]:=unit_or_access choices samples initial Init Legal
   ex before after records i Run L0 L1 Row Mem;first by rewrite High in Contradiction.
 have [Chosen Trap]:=memory_winner_low choices samples initial Init Legal
   ex before after records i Run L0 L1 Row Mem FU Failed.
 split;last first.
 { split;first exact Raised. move=>_. exists i. exact(conj Row Chosen). }
 have [middle _]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L0.
 have [obs [O _]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L1.
 unfold wires in Valid|-*. rewrite -O in Valid|-*.
 have Commit:Store.acc 9772%num(lane_store obs)=[::true].
 { rewrite (commit_slot (actual choices ex) middle obs) in Valid |- *.
   exact(IMCExceptionSystemBreakPage.IMCExceptionSystemBreakPage.valid_bit _ Valid). }
 have [_ [_ [_ Delayed]]]:=slot (actual choices ex) middle obs Commit. exact(Delayed Trap).
Qed.
Theorem terminal_events ex before after records :
 run ex records -> adjacent ex before -> adjacent before after ->
 Store.acc 9626%num(wires after)=[::true;true] ->
 is_zero(Store.acc 9772%num(wires after))=false ->
 terminal_ordinary (wires ex) (wires after) ->
 Store.acc 8462%num(wires after)=[::true] /\ Store.acc 14810%num(wires after)=[::true].
Proof.
 move=>R A B M V Inputs.
 have [F [E _]]:=terminal_decision ex before after records R A B M V Inputs.
 exact(conj F E).
Qed.
End Run.
End IMCExceptionTerminalOrdinary.
