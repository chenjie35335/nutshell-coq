From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require IMCExceptionTvalHigh IMCExceptionPriorPC IMCExceptionSavedEndpoints
 IMCExceptionObservationBoundary.
Module IMCExceptionTvalRun.
Import IMCExceptionTerminalSource.IMCExceptionTerminalSource.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Import IMCExceptionSavedStartup.IMCExceptionSavedStartup.
Import IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionJointIteration.IMCExceptionJointIteration.
Import IMCExceptionRunAlternatives.IMCExceptionRunAlternatives.
Import IMCExceptionSavedOrdinary.IMCExceptionSavedOrdinary.
Import IMCExceptionSavedEndpoints.IMCExceptionSavedEndpoints.
Import IMCExceptionObservedRun.IMCExceptionObservedRun.
Import IMCExceptionPriorPC.IMCExceptionPriorPC.
Import IMCExceptionObservationBoundary.IMCExceptionObservationBoundary.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionReferenceFaultAddress.IMCExceptionReferenceFaultAddress.
Import IMCExceptionOverallRun.IMCExceptionOverallRun.
Local Opaque lo_module_0_stmts Store.acc LoFormalCircuit.LoFormalCircuit.eval_module.
Local Notation mem := IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.memory.

(* Only the eight misaligned memory rows can carry a nonzero reference
   payload in this scope. Ordinary ECALL and EBREAK require no access gate. *)
Definition memory_access_inputs choices samples :=
 observed choices samples (fun d r=>forall i,mem i -> ordinary_trigger r i ->
   is_zero(Store.acc 41530%num d)=true).

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (samples:seq(VarOrder.T*seq bits)).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Let bound:=Nat.pred(LoFormalCircuit.LoFormalCircuit.input_count samples).
Hypothesis Domain:pc_conditions choices samples.
Hypothesis Events:event_inputs choices samples.
Hypothesis Access:memory_access_inputs choices samples.
Hypothesis Format:format_inputs choices samples.
Section Started.
Context (initial:LoCircuit.LoCircuit.circuit_state).
Hypothesis Init:initialized choices samples initial.
Local Notation run := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).
Local Notation step := (edge choices samples initial).
Local Notation ongoing := (invariant choices initial whole).

Lemma no_gap : pending choices samples initial bound -> False.
Proof.
 move=>Gap.
 have Scope:=prefix_scope choices samples Domain.
 exact(event_complete_route choices samples bound Scope Events
   (refine_route_to choices samples bound initial Scope Init Gap)).
Qed.

Lemma active ex before after records op :
 run ex records -> step ex before -> step before after ->
 ongoing before -> tvals before -> wb_event before=true ->
 selected_fault (wires after) op -> Nat.le (cycle choices after) bound -> tvals after.
Proof.
 move=>Run A B Prior Pair WB Row Limit.
 have [_ Law]:=Domain. have [Legal [Startup [_ [PC Net]]]]:=Law initial Init.
 have [Valid _]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw
    (actual choices after) op (proj1 Row).
 have Trigger:=raw_trigger (actual choices after) op Row.
 have [High|[Selected _]]:=IMCExceptionTenWinner.IMCExceptionTenWinner.agree_or_access
   choices samples initial Init Legal Startup ex before after records op Run A B Prior Row.
 - have NotMem:~mem op.
   { move=>Memory. have Off:=Access initial Init ex before after records Run A B Limit Valid op Memory Trigger.
     by rewrite High in Off. }
   have [call Same]:exists call,op=IMCExceptionSystemEvent.IMCExceptionSystemEvent.system_instruction call.
   { destruct op;try exact(False_rect _ (NotMem I)).
     - by exists true.
     - by exists false. }
   subst op. exact(IMCExceptionTvalHigh.IMCExceptionTvalHigh.advance
     choices samples initial Init Legal Startup ex before after records call Run A B Pair WB Row High).
 - have Address:IMCExceptionFaultAddressPair.IMCExceptionFaultAddressPair.address_format
      (wires after) (IMCExceptionWinnerRows.IMCExceptionWinnerRows.kind op).
   { have Canonical:mem op ->
        MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical (effective(wires after)).
     { move=>Memory. split;first by rewrite /effective size_low.
       exact(Format initial Init ex before after records Run A B Limit Valid op Memory Trigger). }
     destruct op;first [exact I|exact(Canonical I)]. }
   exact(proj1(IMCExceptionSavedTrapJoined.IMCExceptionSavedTrapJoined.advance_projection
     choices samples initial Init Legal Startup Net PC false true ex before after records op
     Run A B Prior Pair WB Row (conj Selected Address))).
Qed.

Lemma paired_step ex before after records :
 run ex records -> step ex before -> step before after ->
 tvals before -> Nat.le (cycle choices after) bound -> tvals after.
Proof.
 move=>Run [L0 E0] [L1 E1] Pair Limit.
 have [Along Law]:=Domain.
 have [Legal [Startup [Div [PC Net]]]]:=Law initial Init.
 have F:=IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.supplies_component_boundary
   choices samples initial PC.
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
 { have Hot:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot
     choices initial whole ex records Startup Run Zero.
   rewrite -M in Clear1. rewrite -O in Clear2.
   destruct Run as [rst input s0 first Initialize Eval Prefix Trace|previous current rs Past Link Eval].
   - move=>tag _. rewrite -O -MO. exact(third_saved first middle obs Initialize Hot Clear1 Clear2 tag).
   - destruct Link. discriminate Zero. }
 have Earlier:Nat.le (cycle choices before) (earlier_cycle samples).
 { rewrite (EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ L1) in Limit.
   exact(Nat.pred_le_mono _ _ Limit). }
 have Until:IMCExceptionRFWeakJointRFComponent.IMCExceptionRFWeakJointRFComponent.div_until
     choices samples initial (cycle choices before).
 { move=>point rs Trace Time. exact(Div point rs Trace (Nat.le_trans _ _ _ Time Earlier)). }
 have [Ready|Previous]:=bounded_successors choices samples initial Init Along Legal Startup Net F
   ex records Run before (conj L0 E0) Until;last first.
 { exfalso. apply no_gap.
   destruct Previous as [e [b [a [r [H [X [Y [P [Bad When]]]]]]]]].
   exists e,b,a,r. split;first exact H. split;first exact X. split;first exact Y.
   split;first exact P. split;first exact Bad.
   rewrite (EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ L1) in Limit.
   exact(Nat.le_trans _ _ _ When (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) Limit)). }
 have [Prior _]:=Ready.
 have Event:Store.acc 8462%num(wires after)=[::wb_event before].
 { rewrite /wires -O (IMCExceptionEventDelay.IMCExceptionEventDelay.wb_to_checker (actual choices ex) middle obs)
     M Clear1. reflexivity. }
 have Report:residual choices before after -> False.
 { move=>Bad. apply no_gap. exists ex,before,after,records.
   exact(conj Run (conj (conj L0 E0) (conj (conj L1 E1) (conj Prior (conj Bad Limit))))). }
 case Delayed:(wb_event before).
 - destruct(classify (wires after)) as [[op Hit]|Open].
   + exact(active ex before after records op Run (conj L0 E0)(conj L1 E1) Prior Pair Delayed Hit Limit).
   + exfalso. apply Report. right. split;first exact Delayed. split;first by rewrite Event Delayed.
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
   + have RReset:is_zero(Store.acc 8902%num (wires after))=true
       by rewrite /wires (ActualReferenceReset.ActualReferenceReset.reference_reset_equal (actual choices after)).
     exact(IMCExceptionSavedOrdinary.IMCExceptionSavedOrdinary.advance_projection
       choices samples initial Init Legal Startup false true ex before after records _
       Run Check L0 L1 Positive Pair Delayed (Quiet RReset)).
   + exfalso. apply Report. left. split;first exact Delayed. split;last exact Mismatch.
     by rewrite Event Delayed.
Qed.

Theorem successors current records :
 run current records -> forall after,step current after -> Nat.le (cycle choices after) bound -> tvals after.
Proof.
 move=>Run. induction Run as [rst input s0 first Initialize Eval Prefix Trace|ex before rs Past IH L0 E0].
 - move=>after [Link E] _.
   have Start:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first
     choices initial whole rst input s0 first Initialize Eval Prefix Trace.
   have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Start Link E.
   have [_ Law]:=Domain. have [_ [Startup _]]:=Law initial Init.
   have Hot:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot
     choices initial whole _ _ Startup Start Logic.eq_refl.
   have Clear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
     choices initial whole after _ Startup Future ltac:(destruct Link;reflexivity).
   have [second [Store State]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ Link.
   move=>tag _. rewrite -Store -State. rewrite -Store in Clear.
   exact(second_saved first second Initialize Hot Clear tag).
 - move=>after [L1 E1] Limit.
   have Older:Nat.le (cycle choices before) bound.
   { rewrite (EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ L1) in Limit.
     exact(Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) Limit). }
   exact(paired_step ex before after rs Past (conj L0 E0) (conj L1 E1)
     (IH before (conj L0 E0) Older) Limit).
Qed.

Lemma point_mtval current records :
 run current records -> cycle choices current=bound ->
 lo_assert_backend_wbu_checker_assert_66_31 choices
   (LoFormalExpr.LoFormalExpr.Cycle(cycle choices current))(states choices current).
Proof.
 move=>Run Final.
 have [_ Law]:=Domain. have [_ [Startup _]]:=Law initial Init.
 destruct Run as [rst input s0 first Initialize Eval Prefix Trace|before after rs Past Link E].
 - have Start:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first
     choices initial whole rst input s0 first Initialize Eval Prefix Trace.
   have Hot:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot
     choices initial whole _ _ Startup Start Logic.eq_refl.
   exact(proj1(proj2(proj2(first_five choices samples initial input s0 first Init Hot)))).
 - have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Past Link E.
   have Clear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
     choices initial whole after _ Startup Check ltac:(destruct Link;reflexivity).
   have RReset:is_zero(Store.acc 8902%num(wires after))=true
     by rewrite /wires (ActualReferenceReset.ActualReferenceReset.reference_reset_equal (actual choices after)).
   have Pair:=successors before rs Past after (conj Link E) ltac:(by rewrite Final).
   exact(proj2(IMCExceptionTvalObservation.IMCExceptionTvalObservation.original_tval
     (actual choices after) (from_tvals after Pair) RReset)).
Qed.
End Started.
Theorem generated_mtval result :
 generated_lo_run choices samples=Some result ->
 lo_assert_backend_wbu_checker_assert_66_31 choices (LoFormalCircuit.LoFormalCircuit.observation_phase samples) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run.
 have [initial [Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples
   choices 0%num [::lo_module_0] lo_module_0_ports lo_module_0_stmts samples result OriginalX0Assertion.x0_top_lookup Run.
 have Init:initialized choices samples initial:=Initialize.
 have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count samples.
 case Samples:(LoRunPrefixSamples.LoRunPrefixSamples.samples samples)=>[|sample tail] in Execute.
 - rewrite Samples in Count. cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute. injection Execute as Same.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase samples=LoFormalExpr.LoFormalExpr.Initial
     by unfold LoFormalCircuit.LoFormalCircuit.observation_phase;rewrite -Count.
   rewrite Phase -Same. exact(proj1(proj2(proj2(initial_five choices samples initial Init)))).
 - rewrite Samples in Count. have Prefix:LoRunPrefixSamples.LoRunPrefixSamples.samples samples=(sample::tail)++[::]by rewrite Samples cats0.
   have [current [records [Execution [State Cycle]]]]:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix
     choices samples initial sample tail [::] (LoCircuit.LoCircuit.final_state result) Prefix Init Execute.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase samples=LoFormalExpr.LoFormalExpr.Cycle(cycle choices current).
   { unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Cycle. }
   rewrite Phase -State. apply(point_mtval initial Init current records Execution).
   by rewrite /bound -Count Cycle.
Qed.
End Run.
Print Assumptions generated_mtval.
End IMCExceptionTvalRun.
