From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionSavedObservation IMCExceptionEventStartup IMCExceptionSavedStartup IMCExceptionSavedDecide IMCExceptionObservedRun.
Module IMCExceptionSavedRun.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Import IMCExceptionSavedStartup.IMCExceptionSavedStartup.
Import IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionJointIteration.IMCExceptionJointIteration.
Import IMCExceptionRunAlternatives.IMCExceptionRunAlternatives.
Import IMCExceptionSavedOrdinary.IMCExceptionSavedOrdinary.
Import IMCExceptionSavedTrapJoined.IMCExceptionSavedTrapJoined.
Import IMCExceptionObservedRun.IMCExceptionObservedRun.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Local Notation run := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).
Local Notation step := (edge choices samples initial).
Local Notation ongoing := (invariant choices initial whole).
Local Notation missing := (pending choices samples initial).
Section Scope.
Variable full:bool.
Definition tracked (p:point choices) := saved_for full p /\ cause_support(wires p).
Definition row_gap bound :=
 exists ex before after records op, run ex records /\ step ex before /\ step before after /\
   ongoing before /\ saved_for full before /\ wb_event before=true /\ selected_fault (wires after) op /\
   ~fields_for choices full ex after op /\ Nat.le (cycle choices after) bound.
Definition blocked bound := missing bound \/ row_gap bound.

Lemma later n m : Nat.le n m -> blocked n -> blocked m.
Proof.
 move=>LE [Gap|Gap].
 - left. destruct Gap as [e [b [a [r [H [X [Y [Pre [Reason Bound]]]]]]]]].
   exists e,b,a,r. exact(conj H (conj X (conj Y (conj Pre (conj Reason (Nat.le_trans _ _ _ Bound LE)))))).
 - right. destruct Gap as [e [b [a [r [op [H [X [Y [Pre [Pair [WB [Row [Reason Bound]]]]]]]]]]]]].
   exists e,b,a,r,op. split;first exact H. split;first exact X. split;first exact Y.
   split;first exact Pre. split;first exact Pair. split;first exact WB. split;first exact Row.
   exact(conj Reason (Nat.le_trans _ _ _ Bound LE)).
Qed.

Hypothesis Init:initialized choices samples initial.
Hypothesis Domain:conditions choices samples.

Lemma paired_step ex before after records :
 run ex records -> step ex before -> step before after -> saved_for full before ->
 tracked after \/ blocked (cycle choices after).
Proof.
 move=>Run [L0 E0] [L1 E1] Pair.
 have [Along Law]:=Domain.
 have [Legal [Startup [Div [Format Net]]]]:=Law initial Init.
 have F:=IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.supplies_component_boundary
   choices samples initial Format.
 have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run L0 E0.
 have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ WB L1 E1.
 have Clear1:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
   choices initial whole before _ Startup WB ltac:(destruct L0;reflexivity).
 have Clear2:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
   choices initial whole after _ Startup Check ltac:(destruct L1;reflexivity).
 have [middle [M MW]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L0.
 have [obs [O MO]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L1.
 have Positive:0<cycle choices ex \/ cycle choices ex=0 by case:(cycle choices ex);auto.
 destruct Positive as [Positive|Zero];last first.
 { left.
   have Hot:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot
     choices initial whole ex records Startup Run Zero.
   rewrite -M in Clear1. rewrite -O in Clear2.
   destruct Run as [rst input s0 first Initialize Eval Prefix Trace|previous current rs Past Link Eval].
   - split.
     + intros tag _. rewrite -O -MO. exact(third_saved first middle obs Initialize Hot Clear1 Clear2 tag).
     + have [Off [_ Same]]:=IMCExceptionEventStartup.IMCExceptionEventStartup.second_delay first middle obs Hot.
       rewrite /wires -O. split;first exact Same. by rewrite Off.
   - destruct Link. discriminate Zero. }
 have [Ready|Previous]:=all_successors choices samples initial Init Along Legal Startup Net Div F
   ex records Run before (conj L0 E0);last first.
 { right. apply(later (cycle choices before));last by left.
   rewrite (EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ L1).
   exact(Nat.le_succ_diag_r _). }
 have [Prior _]:=Ready.
 have Event:Store.acc 8462%num(wires after)=[::wb_event before].
 { rewrite /wires -O (IMCExceptionEventDelay.IMCExceptionEventDelay.wb_to_checker (actual choices ex) middle obs)
     M Clear1. reflexivity. }
 have Report:residual choices before after -> blocked (cycle choices after).
 { move=>Bad. left. exists ex,before,after,records.
   exact(conj Run (conj (conj L0 E0) (conj (conj L1 E1) (conj Prior (conj Bad (Nat.le_refl _)))))). }
 case Delayed:(wb_event before).
 - destruct(classify (wires after)) as [[op Hit]|Open].
   + destruct(IMCExceptionSavedDecide.IMCExceptionSavedDecide.select_for full ex after op) as [Good|Missing].
     * left. exact(IMCExceptionSavedTrapJoined.IMCExceptionSavedTrapJoined.advance
       choices samples initial Init Legal Startup Net Format full ex before after records op Run
       (conj L0 E0) (conj L1 E1) Prior Pair Delayed Hit Good).
     * right. right. exists ex,before,after,records,op. split;first exact Run.
       split;first exact(conj L0 E0). split;first exact(conj L1 E1). split;first exact Prior.
       split;first exact Pair. split;first exact Delayed. split;first exact Hit.
       exact(conj Missing (Nat.le_refl _)).
   + right. apply Report. right. split;first exact Delayed. split;first by rewrite Event Delayed.
     split;last exact Open.
     have [_ [_ [Flush [_ Capture]]]]:=IMCExceptionCapturedOwner.IMCExceptionCapturedOwner.recovered
       choices reset_sample initial whole Init Legal Startup ex before records Run L0 Delayed.
     have Clear0:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
       choices initial whole ex records Startup Run Positive.
     unfold wires in Capture,Flush|-*.
     rewrite -O (IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.commit_slot (actual choices ex) middle obs)
       M Clear1 Clear0 -(IMCExceptionFaultOwnerPayload.IMCExceptionFaultOwnerPayload.flush_alias (actual choices ex)) Flush Capture.
     reflexivity.
 - destruct(IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.ordinary (wires after)) as [Quiet|Mismatch].
   + left. have RReset:is_zero(Store.acc 8902%num (wires after))=true
       by rewrite /wires (ActualReferenceReset.ActualReferenceReset.reference_reset_equal (actual choices after)).
     split.
     * exact(IMCExceptionSavedOrdinary.IMCExceptionSavedOrdinary.advance choices samples initial Init Legal Startup
         full ex before after records _ Run Check L0 L1 Positive Pair Delayed (Quiet RReset)).
     * have QuietWB : ~~is_zero(Store.acc 41924%num(lane_store middle))=false by rewrite M;exact Delayed.
       have [Sync Off]:=IMCExceptionEventHistory.IMCExceptionEventHistory.ordinary
         (actual choices ex) middle obs (or_intror QuietWB) ltac:(rewrite O;exact Quiet).
       rewrite /wires -O. split;first exact Sync. by rewrite Off.
   + right. apply Report. left. split;first exact Delayed. split;last exact Mismatch.
     by rewrite Event Delayed.
Qed.

Theorem successors current records :
 run current records -> forall after,step current after ->
 tracked after \/ blocked (cycle choices after).
Proof.
 move=>Run. induction Run as [rst input s0 first Initialize Eval Prefix Trace|ex before rs Past IH L0 E0].
 - move=>after [Link E]. left.
   have Start:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first
     choices initial whole rst input s0 first Initialize Eval Prefix Trace.
   have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Start Link E.
   have [_ Law]:=Domain. have [_ [Startup _]]:=Law initial Init.
   have Hot:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot
     choices initial whole _ _ Startup Start Logic.eq_refl.
   have Clear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
     choices initial whole after _ Startup Future ltac:(destruct Link;reflexivity).
   have [second [Store State]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ Link.
   split.
   + intros tag _. rewrite -Store -State. rewrite -Store in Clear.
     exact(second_saved first second Initialize Hot Clear tag).
   + have [Off [_ Same]]:=IMCExceptionEventStartup.IMCExceptionEventStartup.first_delay first second Hot.
     rewrite /wires -Store. split;first exact Same. by rewrite Off.
 - move=>after [L1 E1]. destruct(IH before (conj L0 E0))as[[Pair _]|Old].
   + exact(paired_step ex before after rs Past (conj L0 E0) (conj L1 E1) Pair).
   + right. apply(later (cycle choices before));last exact Old.
     rewrite (EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ L1).
     exact(Nat.le_succ_diag_r _).
Qed.

End Scope.

Hypothesis Init:initialized choices samples initial.
Hypothesis Domain:conditions choices samples.

Theorem positive_assertions current records :
 run current records -> 0<cycle choices current ->
 let phase:=LoFormalExpr.LoFormalExpr.Cycle(cycle choices current) in let st:=states choices current in
 (lo_assert_backend_wbu_checker_assert_89_8 choices phase st /\
  lo_assert_backend_wbu_checker_assert_73_24 choices phase st /\
  lo_assert_backend_wbu_checker_assert_66_31 choices phase st /\
  lo_assert_backend_wbu_checker_assert_65_32 choices phase st /\
  lo_assert_backend_wbu_checker_assert_64_33 choices phase st) \/ blocked true (cycle choices current).
Proof.
 move=>Run Positive phase st.
 have [_ Law]:=Domain. have [_ [Startup _]]:=Law initial Init.
 have Clear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
   choices initial whole current records Startup Run Positive.
 have RefClear:is_zero(Store.acc 8902%num (wires current))=true
   by rewrite /wires (ActualReferenceReset.ActualReferenceReset.reference_reset_equal (actual choices current)).
 have [[Pair [Sync Cause]]|Open]:tracked true current \/ blocked true (cycle choices current).
 { destruct Run as [rst input s0 first Initialize Eval Prefix Trace|before after rs Past L E].
   - discriminate Positive.
   - exact(successors true Init Domain before rs Past after (conj L E)). }
 - left. split.
   + apply (IMCExceptionSyncedEvents.IMCExceptionSyncedEvents.payload (actual choices current) Sync
        IMCExceptionEventCases.IMCExceptionEventCases.Cause8).
     move=>_ Active _ _. exact(Cause Active).
   + have [S M]:=IMCExceptionTvalObservation.IMCExceptionTvalObservation.original_tval
     (actual choices current) (fun k=>Pair(Tval k) Logic.eq_refl) RefClear.
   exact(conj S (conj M (IMCExceptionSavedObservation.IMCExceptionSavedObservation.saved_observation
     (actual choices current) (fun k=>Pair(Machine k) I) RefClear))).
 - by right.
Qed.
Theorem positive_codes current records :
 run current records -> 0<cycle choices current ->
 let phase:=LoFormalExpr.LoFormalExpr.Cycle(cycle choices current) in let st:=states choices current in
 (lo_assert_backend_wbu_checker_assert_89_8 choices phase st /\
  lo_assert_backend_wbu_checker_assert_65_32 choices phase st /\
  lo_assert_backend_wbu_checker_assert_64_33 choices phase st) \/ blocked false (cycle choices current).
Proof.
 move=>Run Positive phase st.
 have [_ Law]:=Domain. have [_ [Startup _]]:=Law initial Init.
 have Clear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
   choices initial whole current records Startup Run Positive.
 have RefClear:is_zero(Store.acc 8902%num (wires current))=true
   by rewrite /wires (ActualReferenceReset.ActualReferenceReset.reference_reset_equal (actual choices current)).
 have [[Pair [Sync Cause]]|Open]:tracked false current \/ blocked false (cycle choices current).
 { destruct Run as [rst input s0 first Initialize Eval Prefix Trace|before after rs Past L E].
   - discriminate Positive.
   - exact(successors false Init Domain before rs Past after (conj L E)). }
 - left. split.
   + apply (IMCExceptionSyncedEvents.IMCExceptionSyncedEvents.payload (actual choices current) Sync
        IMCExceptionEventCases.IMCExceptionEventCases.Cause8).
     move=>_ Active _ _. exact(Cause Active).
   + exact(IMCExceptionSavedObservation.IMCExceptionSavedObservation.saved_observation
       (actual choices current) (fun k=>Pair(Machine k) I) RefClear).
 - by right.
Qed.
End Run.
End IMCExceptionSavedRun.
