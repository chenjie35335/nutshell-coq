From NutProof Require IMCExceptionRouting.
From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionFirstRelease IMCExceptionCapturedOwner IMCExceptionOwnerDecision.
Module IMCExceptionRunAlternatives.
Import ActualRegisterLane.ActualRegisterLane EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionJointIteration.IMCExceptionJointIteration IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionRFWeakJointRFComponent.IMCExceptionRFWeakJointRFComponent.
Import IMCExceptionMemoryOwner.IMCExceptionMemoryOwner.
Import IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq (VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head (LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Local Notation step := (edge choices samples initial).
Local Notation history := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).
Local Notation ongoing := (invariant choices initial whole).
Definition advanced (p:point choices) :=
 ongoing p /\ context_at choices initial whole (cycle choices p) (wires p).

(* Residual rows are deliberately not called mismatches. An instruction
   selected outside the ten rows may itself be an event on both machines.
   Both witnesses come with actual linked states and a synchronized past. *)
Definition residual (before after:point choices) :=
 (wb_event before=false /\ Store.acc 8462%num (wires after)=[::false] /\
   is_zero(Store.acc 8902%num(wires after))=true /\
   is_zero(Store.acc 9772%num(wires after))=false /\
   is_zero(Store.acc 14810%num(wires after))=false) \/
 (wb_event before=true /\ Store.acc 8462%num (wires after)=[::true] /\
   Store.acc 9772%num (wires after)=[::true] /\
   forall i,~selected_fault (wires after) i).
Definition pending bound :=
 exists ex before after records, history ex records /\ step ex before /\ step before after /\
   ongoing before /\ residual before after /\ Nat.le (cycle choices after) bound.

Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Along:lo_assumptions_along choices samples.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Hypothesis Startup:IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole.
Hypothesis Net:IMCExceptionRouting.IMCExceptionRouting.routing choices initial whole.
Hypothesis Div:div_admissible choices samples initial.
Hypothesis Format:observed_canonical choices samples initial.

Lemma pair_at ex before after records:
 div_at after ->
 history ex records -> step ex before -> step before after -> ongoing before ->
 advanced after \/ pending (cycle choices after).
Proof.
 move=>Check Run [L0 E0] [L1 E1] Prev.
 have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run L0 E0.
 have Core:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
   choices initial whole before _ Startup WB ltac:(destruct L0;reflexivity).
 have [middle [obs [M O]]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.two_views
   _ _ _ _ _ _ L0 L1.
 have Event:Store.acc 8462%num(wires after)=[::wb_event before].
 { rewrite /wires -O (IMCExceptionEventDelay.IMCExceptionEventDelay.wb_to_checker (actual choices ex) middle obs)
     M Core. reflexivity. }
 have Report:residual before after -> pending (cycle choices after).
 { move=>Bad. exists ex,before,after,records.
   exact(conj Run (conj (conj L0 E0) (conj (conj L1 E1) (conj Prev (conj Bad (Nat.le_refl _)))))). }
 case Delayed:(wb_event before).
 - have [Positive [Live [Flush [Fault Capture]]]]:=IMCExceptionCapturedOwner.IMCExceptionCapturedOwner.recovered
     choices reset_sample initial whole Init Legal Startup ex before records Run L0 Delayed.
   destruct (classify (wires after)) as [[op [Active Condition]]|Open].
   + left. exact(trapped choices samples initial Init Legal Startup ex before after records op
       Run (conj L0 E0) (conj L1 E1) Prev Positive Live Flush Fault Capture Active Condition).
   + right. apply Report. right. split;first exact Delayed. split;first by rewrite Event Delayed.
     split;last exact Open.
     have Ready:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
       choices initial whole ex records Startup Run Positive.
     unfold wires in Capture,Flush |- *.
     rewrite -O (IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.commit_slot (actual choices ex) middle obs)
       M Core Ready -(IMCExceptionFaultOwnerPayload.IMCExceptionFaultOwnerPayload.flush_alias (actual choices ex)) Flush Capture.
     reflexivity.
 - destruct (IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.ordinary (wires after)) as [Quiet|Mismatch].
   + left. exact(normal choices samples initial Init Along Legal Startup Net Format before after _ Check WB
       (conj L1 E1) Prev Core Delayed Quiet).
   + right. apply Report. left. split;first exact Delayed. split;last exact Mismatch.
     by rewrite Event Delayed.
Qed.

Lemma pair ex before after records:
 history ex records -> step ex before -> step before after -> ongoing before ->
 advanced after \/ pending (cycle choices after).
Proof.
 move=>Run [L0 E0] [L1 E1] Prior.
 have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run L0 E0.
 have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ WB L1 E1.
 exact(pair_at ex before after records (Div after _ Future) Run (conj L0 E0)(conj L1 E1) Prior).
Qed.

Theorem bounded_successors current records:
 history current records -> forall after,step current after ->
 div_until choices samples initial (cycle choices after) ->
 advanced after \/ pending (cycle choices after).
Proof.
 move=>Run. induction Run as [rst input s0 first Initialize Eval Prefix Trace|ex before rs Past IH L0 E0].
 - move=>after [Link E] _. left.
   have Start:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first
     choices initial whole rst input s0 first Initialize Eval Prefix Trace.
   exact(IMCExceptionFirstRelease.IMCExceptionFirstRelease.step choices rst initial whole input s0 first
      Initialize Eval Start after Legal Startup Link E).
 - move=>after [L1 E1] Until.
   have Older:div_until choices samples initial (cycle choices before).
   { move=>p pr Hp Bound. apply(Until p pr Hp).
     rewrite (EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ L1).
     exact(Nat.le_trans _ _ _ Bound (Nat.le_succ_diag_r _)). }
   destruct (IH before (conj L0 E0) Older) as [[Prior _]|Old].
   + have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Past L0 E0.
     have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ WB L1 E1.
     exact(pair_at ex before after rs (Until after _ Future (Nat.le_refl _)) Past (conj L0 E0) (conj L1 E1) Prior).
   + right. destruct Old as [e [b [a [r [H [X [Y [Pre [Reason Bound]]]]]]]]].
     exists e,b,a,r. split;first exact H. split;first exact X. split;first exact Y.
     split;first exact Pre. split;first exact Reason.
     rewrite (EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ L1).
     exact(Nat.le_trans _ _ _ Bound (Nat.le_succ_diag_r _)).
Qed.

Theorem all_successors current records:
 history current records -> forall after,step current after ->
 advanced after \/ pending (cycle choices after).
Proof.
 move=>Run after Link. exact(bounded_successors current records Run after Link (restrict_div _ _ _ _ Div)).
Qed.
Theorem bounded_positive current records :
 div_until choices samples initial (cycle choices current) ->
 history current records -> 0<cycle choices current ->
 advanced current \/ pending (cycle choices current).
Proof.
 move=>Until Run Positive. destruct Run as [rst input s0 first Initialize Eval Prefix Trace|before after rs Past L E].
 - discriminate Positive.
 - exact(bounded_successors before rs Past after (conj L E) Until).
Qed.
Theorem positive current records :
 history current records -> 0<cycle choices current ->
 advanced current \/ pending (cycle choices current).
Proof.
 move=>Run Positive. destruct Run as [rst input s0 first Initialize Eval Prefix Trace|before after rs Past L E].
 - discriminate Positive.
 - exact(all_successors before rs Past after (conj L E)).
Qed.
End Run.
Print Assumptions bounded_positive.
Print Assumptions pair.
Print Assumptions positive.
End IMCExceptionRunAlternatives.
