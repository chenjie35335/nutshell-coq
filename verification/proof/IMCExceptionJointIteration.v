From NutProof Require IMCExceptionRouting.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCNoExceptionActualPoint IMActualKnownRFProgress.
From NutProof Require IMCExceptionOrdinaryBankStep IMCExceptionOwnerSpine IMCExceptionEventTransition.
Module IMCExceptionJointIteration.
Import ActualRegisterLane.ActualRegisterLane EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Import IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.
Import IMCExceptionEventHistory.IMCExceptionEventHistory.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionRFWeakJointRFComponent.IMCExceptionRFWeakJointRFComponent.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionReferenceOriginRows.IMCExceptionReferenceOriginRows.
Import IMCExceptionMemoryOwner.IMCExceptionMemoryOwner.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.

(* All three components describe the same point. The reference ledger
   and the physical nonzero bank survive redirect cancellation. *)
Definition invariant choices initial whole (p:point choices):Prop :=
 exists (a:coupled choices initial whole p) events,
 ledger_history choices (cycle choices p) (states choices p) (tokens choices p) (stores choices p) events /\
 IMCExceptionEventHistory.IMCExceptionEventHistory.prefix choices initial whole (cycle choices p).

Section Step.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq (VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head (LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Along:lo_assumptions_along choices samples.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Hypothesis Startup:IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole.
Hypothesis Net:IMCExceptionRouting.IMCExceptionRouting.routing choices initial whole.
Hypothesis Format:observed_canonical choices samples initial.

Definition edge (a b:point choices):Prop :=
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole a b /\
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (cycle choices b))
  1 [::lo_module_0] 0%num [::] (states choices a) (inputs choices b) false=Some (states choices b).

Lemma advance_event before after records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 edge before after ->
 IMCExceptionEventHistory.IMCExceptionEventHistory.prefix choices initial whole (cycle choices before) ->
 synced (wires after) ->
 IMCExceptionEventHistory.IMCExceptionEventHistory.prefix choices initial whole (cycle choices after).
Proof.
 move=>Run [Link Eval] Prior Here.
 have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run Link Eval.
 have Point:=IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reached _ _ _ _ _ Future.
 have Clock:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Link.
 change (DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole (cycle choices after) (wires after)) in Point.
 rewrite Clock in Point |- *.
 exact(IMCExceptionEventHistory.IMCExceptionEventHistory.advance _ _ _ _ _ Prior Point Here).
Qed.

Theorem normal before after records:
 div_at after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 edge before after -> invariant choices initial whole before ->
 is_zero (Store.acc 1297%num (wires before))=true ->
 wb_event before=false ->
 (is_zero (Store.acc 8902%num (wires after))=true ->
  is_zero (Store.acc 9772%num (wires after))=false ->
  is_zero (Store.acc 14810%num (wires after))=true) ->
 invariant choices initial whole after /\ context_at choices initial whole (cycle choices after) (wires after).
Proof.
 move=>Div Run [Link Eval] [old [events [History Prior]]] Core Plain Quiet.
 have LocalStep:IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial whole before after
   :=conj Legal (conj Plain Quiet).
 have [Turn Off]:=IMCExceptionRFTurn.IMCExceptionRFTurn.from_history _ _ _ _ _ LocalStep Startup Prior Link.
 have Current:synced (wires after).
 { move=>Reset. rewrite /wires Off.
   case Valid:(is_zero (Store.acc 9772%num (lane_store (actual choices after))));first reflexivity.
   by rewrite (Quiet Reset Valid). }
 have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run Link Eval.
 have Clear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
    choices initial whole after _ Startup Future ltac:(destruct Link;reflexivity).
 have [next_events [Next [NextBank _]]]:=IMCExceptionOrdinaryBankStep.IMCExceptionOrdinaryBankStep.actual_next_ledger_and_original_bank
   choices samples initial before after records events old Init Along Turn Run Link Eval History
   (bank _ _ _ _ old) Net Div Format.
 have [next]:=IMCExceptionOrdinarySuccessor.IMCExceptionOrdinarySuccessor.step
   choices samples initial before after records old Init LocalStep Run Link Eval Core Clear Startup Net NextBank.
 split;last exact(proj2 Turn). exists next,next_events.
 exact(conj Next (advance_event before after records Run (conj Link Eval) Prior Current)).
Qed.

Theorem trapped ex before after records opcode:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 edge ex before -> edge before after -> invariant choices initial whole before ->
 0<cycle choices ex ->
 Store.acc 8009%num (wires ex)=[::true] -> Store.acc 7951%num (wires ex)=[::false] ->
 IMCExceptionWriteback.IMCExceptionWriteback.fault_owner (wires ex) ->
 is_zero (Store.acc 8256%num (wires ex))=false ->
 is_zero (Store.acc (key opcode) (wires after))=false -> event_condition opcode (wires after) ->
 invariant choices initial whole after /\ context_at choices initial whole (cycle choices after) (wires after).
Proof.
 move=>Run [First Eval0] [Link Eval] [old [events [History Prior]]] Positive Live Flush Fault Capture Active Condition.
 have [Event [Commit [next Effects]]]:=IMCExceptionOwnerSpine.IMCExceptionOwnerSpine.matched_step
   choices samples initial reset_sample ex before after records old opcode
   Init Legal Startup Run First Eval0 Link Eval Positive Live Flush Fault Capture Active Condition.
 have Presented:is_zero(Store.acc 9772%num (wires after))=false by rewrite Commit.
 have Raised:=owner_raises (actual choices after) opcode Presented Active Condition.
 have Current:=IMCExceptionEventHistory.IMCExceptionEventHistory.active (actual choices after) Event Presented Raised.
 have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run First Eval0.
 have [next_events Next]:=IMActualKnownRFProgress.IMActualKnownRFProgress.advance_ledger
   choices initial whole before after events Link Eval History.
 split.
 - exists next,next_events. exact(conj Next (advance_event before after _ WB (conj Link Eval) Prior Current)).
 - split;first exact Legal. split;first exact Startup. split.
   + rewrite (EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Link). exact Prior.
   + right. exists opcode. split;first exact Active.
     destruct opcode;cbn [event_condition IMCExceptionQueueReference.IMCExceptionQueueReference.fault_address IMCExceptionFaultRowsAddress.IMCExceptionFaultRowsAddress.address_condition] in Condition |- *;auto.
Qed.
End Step.
End IMCExceptionJointIteration.
