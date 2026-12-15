From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require IMWeakPCFrontier IMCPC45ObservedFormatBoundary IMStrictLinkedCheckerWindow PC45ActualEnable.
From NutProof Require IMCExceptionEPCStep IMCExceptionSavedEndpoints IMCExceptionObservedHead
 IMCExceptionReferenceStrictRun IMCExceptionOverallRun IMCExceptionObservationBoundary.
Module IMCExceptionEPCRun.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionJointIteration.IMCExceptionJointIteration.
Import IMCExceptionRunAlternatives.IMCExceptionRunAlternatives.
Import IMCExceptionSavedOrdinary.IMCExceptionSavedOrdinary.
Import IMCExceptionSavedEndpoints.IMCExceptionSavedEndpoints.
Import IMCExceptionSavedStartup.IMCExceptionSavedStartup.
Import IMCExceptionOverallRun.IMCExceptionOverallRun.
Import IMCExceptionObservedRun.IMCExceptionObservedRun.
Import IMCExceptionObservationBoundary.IMCExceptionObservationBoundary.
Import IMCExceptionEPCStep.IMCExceptionEPCStep.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Hypothesis Domain:conditions choices samples.
Section History.
Context (initial:LoCircuit.LoCircuit.circuit_state).
Hypothesis Init:initialized choices samples initial.
Local Notation run := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).
Local Notation step := (edge choices samples initial).
Local Notation ongoing := (invariant choices initial whole).
Local Notation missing := (pending choices samples initial).
Local Notation matched := (fun p=>paired_epc(actual choices p)).

Lemma advance_epc ex before after records :
 run ex records -> step ex before -> step before after ->
 ongoing before -> ongoing after -> matched before -> matched after.
Proof.
 move=>History [L0 E0] [L1 E1] [state Events] [later [events [_ Prefix]]] Pair.
 have [_ Law]:=Domain. have [Legal [Startup [_ [Format Net]]]]:=Law initial Init.
 have Past:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ History L0 E0.
 have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Past L1 E1.
 have Positive:0<cycle choices after by destruct L1;reflexivity.
 have [middle [W MW]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L0.
 have [obs [O MO]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L1.
 have Prev:paired_epc middle by unfold paired_epc;rewrite W MW.
 have WClear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
   choices initial whole before _ Startup Past ltac:(destruct L0;reflexivity).
 have Clear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
   choices initial whole after _ Startup Check Positive.
 unfold paired_epc. rewrite -O -MO. change(paired_epc obs).
 have First:0<cycle choices ex \/ cycle choices ex=0 by case:(cycle choices ex);auto.
 destruct First as [First|Zero];last first.
 { have Hot:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot
     choices initial whole ex records Startup History Zero.
   rewrite -W in WClear. rewrite -O in Clear.
   destruct History as [rst input s0 first Initialize Eval P Trace|previous current rs Old Link Eval].
   - exact(third_saved first middle obs Initialize Hot WClear Clear tag).
   - destruct Link. discriminate Zero. }
 have Reset0:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
   choices initial whole ex records Startup History First.
 have Reset:is_zero(Store.acc 41544%num(wires ex))=true
   by rewrite /wires (MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal (actual choices ex)).
 have RReset:is_zero(Store.acc 8902%num(wires after))=true
   by rewrite /wires (ActualReferenceReset.ActualReferenceReset.reference_reset_equal (actual choices after)).
 have Sync:Store.acc 8462%num(wires after)=[::~~is_zero(Store.acc 9772%num(wires after)) &&
       ~~is_zero(Store.acc 14810%num(wires after))] := Prefix _ _ (Nat.le_refl _) (IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reached _ _ _ _ _ Check) RReset.
 have Delay:Store.acc 8462%num(wires after)=[::wb_event before].
 { rewrite /wires -O (IMCExceptionEventDelay.IMCExceptionEventDelay.wb_to_checker (actual choices ex) middle obs)
     W WClear. reflexivity. }
 rewrite Delay in Sync.
 case WB:(wb_event before);last first.
 { have NoEvent:is_zero(Store.acc 9772%num(wires after))=false ->
       is_zero(Store.acc 14810%num(wires after))=true.
   { move=>Valid. case Quiet:(is_zero(Store.acc 14810%num(wires after)));first reflexivity.
     by rewrite WB Valid Quiet in Sync. }
   have [Base _]:=legal_ports choices samples initial Init Legal ex records History.
   have [_ NoCSR]:=legal_ports choices samples initial Init Legal after _ Check.
   have Off:~~is_zero(Store.acc 41924%num(lane_store middle))=false by rewrite W.
   have [NoTrap _]:=IMCExceptionEventDelay.IMCExceptionEventDelay.wb_normal (actual choices ex) middle Reset0 Off.
   apply(IMCExceptionEPCStep.IMCExceptionEPCStep.regular (actual choices ex) middle obs Prev Reset NoTrap Base).
   - by rewrite O.
   - rewrite /IMCExceptionReferenceHold.IMCExceptionReferenceHold.ordinary O.
     move=>Valid. exact(conj(NoEvent Valid)(NoCSR Valid)). }
 have Valid:is_zero(Store.acc 9772%num(wires after))=false.
 { case V:(is_zero(Store.acc 9772%num(wires after)));last reflexivity. by rewrite WB V in Sync. }
 have Event:is_zero(Store.acc 14810%num(wires after))=false.
 { case V:(is_zero(Store.acc 14810%num(wires after)));last reflexivity. by rewrite WB Valid V in Sync. }
 have [_ [_ [_ [_ Capture]]]]:=IMCExceptionCapturedOwner.IMCExceptionCapturedOwner.recovered
   choices reset_sample initial whole Init Legal Startup ex before records History L0 WB.
 have IRQ:=IMCLegalInterruptPayloadStrictRun.IMCLegalInterruptPayloadStrictRun.raise_intr_zero
   choices reset_sample initial whole Init Legal ex records History.
 have [_ [Trap _]]:=IMCExceptionCapturedOwner.IMCExceptionCapturedOwner.ports
   choices initial whole ex before L0 ltac:(unfold wires;by rewrite IRQ) WB.
 have Raised:is_zero(Store.acc 42680%num(wires ex))=false by rewrite Trap.
 have [owner Slot]:exists owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (tokens choices after)=Some owner.
 { case Token:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (tokens choices after))=>[owner|];first by exists owner.
   have Empty:=IMCPCExpectedCursorQuietStep.IMCPCExpectedCursorQuietStep.checker_empty_valid_zero
     choices initial whole after _ Check Token.
   by rewrite Valid in Empty. }
 have [Frontier Owner]:=IMCExceptionObservedHead.IMCExceptionObservedHead.frontier_at_checker
   choices initial whole before after _ state owner Past L1 E1 Net Clear Slot.
 have Low:IMWeakPCFrontier.IMWeakPCFrontier.low_frontier middle (tokens choices before).
 { unfold IMWeakPCFrontier.IMWeakPCFrontier.low_frontier. by rewrite W MW. }
 have Good:IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.local_format obs.
 { unfold IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.local_format,
     IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.observation.
   rewrite O. exact(Format after _ Check). }
 have XLEN:=IMCExceptionReferenceStrictRun.IMCExceptionReferenceStrictRun.xlen_after_startup
   choices initial whole Startup after _ Check Positive.
 have RV64:Store.acc 14551%num(lane_store obs)=from_nat 8 64.
 { rewrite O MisaReferenceModeInvariant.MisaReferenceModeInvariant.actual_value XLEN. reflexivity. }
 have Nondeleg:=SupervisorDelegationIMCLegalZero.SupervisorDelegationIMCLegalZero.actual_imc_deleg_s_zero
   choices reset_sample initial whole Init Legal ex records History.
 have Medeleg:=ReferenceSoftwareCSRIMCLegalStrictRun.ReferenceSoftwareCSRIMCLegalStrictRun.actual_zero
   choices _ initial whole Init Legal after _ Check DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg.
 have Machine:=ReferenceSupervisorCSRIMCLegalZeroStep.ReferenceSupervisorCSRIMCLegalZeroStep.delegation_zero
   (actual choices after) Medeleg.
 unfold wires in Valid,Event. rewrite -O in Clear,Valid,Event,Machine.
 have Canonical:=Good (PC45ActualEnable.PC45ActualEnable.actual_enable obs Valid Clear).
 have Equal:=(proj2(IMWeakPCFrontier.IMWeakPCFrontier.observed_match_iff_canonical
   choices _ _ _ _ _ _ _ middle obs (tokens choices before) owner Low Owner)) Canonical.
 exact((proj2(IMCExceptionEPCStep.IMCExceptionEPCStep.trapping (actual choices ex) middle obs
   Capture Reset Raised Nondeleg IRQ Clear Valid Event Machine RV64)) Equal).
Qed.

(* The synchronization invariant alone is enough. In particular there is
   no requirement on matching winning causes at earlier paired events. *)
Theorem successors_epc current records :
 run current records -> forall after,step current after ->
 (ongoing after /\ matched after) \/ missing (cycle choices after).
Proof.
 move=>Run. have [Along Law]:=Domain.
 have [Legal [Startup [Div [Format Net]]]]:=Law initial Init.
 have F:=IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.supplies_component_boundary
   choices samples initial Format.
 induction Run as [rst input s0 first Initialize Eval P Trace|ex before rs Past IH L0 E0].
 - move=>after [Link E]. left.
   have Start:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first
     choices initial whole rst input s0 first Initialize Eval P Trace.
   have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Start Link E.
   split.
   + exact(proj1(IMCExceptionFirstRelease.IMCExceptionFirstRelease.step choices rst initial whole input s0 first
       Initialize Eval Start after Legal Startup Link E)).
   + have Hot:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot
       choices initial whole _ _ Startup Start Logic.eq_refl.
     have Clear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
       choices initial whole after _ Startup Future ltac:(destruct Link;reflexivity).
     have [second [Store State]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ Link.
     unfold paired_epc. rewrite -Store -State. rewrite -Store in Clear.
     exact(second_saved first second Initialize Hot Clear tag).
 - move=>after [L1 E1]. destruct(IH before (conj L0 E0)) as [[Prev Old]|Gap].
   + have [[Next _]|Gap]:=pair choices samples initial Init Along Legal Startup Net Div F
      ex before after rs Past (conj L0 E0) (conj L1 E1) Prev;last by right.
     left. split;first exact Next.
     exact(advance_epc ex before after rs Past (conj L0 E0) (conj L1 E1) Prev Next Old).
   + right. destruct Gap as [e [b [a [r [H [X [Y [Pre [Reason Bound]]]]]]]]].
     exists e,b,a,r. split;first exact H. split;first exact X. split;first exact Y.
     split;first exact Pre. split;first exact Reason.
     rewrite(EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ L1).
     exact(Nat.le_trans _ _ _ Bound (Nat.le_succ_diag_r _)).
Qed.

Theorem point_epc current records :
 run current records ->
 lo_assert_backend_wbu_checker_assert_64_33 choices
   (LoFormalExpr.LoFormalExpr.Cycle(cycle choices current))(states choices current) \/ missing(cycle choices current).
Proof.
 move=>History. have [_ Law]:=Domain. have [_ [Startup _]]:=Law initial Init.
 destruct History as [rst input s0 first Initialize Eval P Trace|ex before rs Past L0 E0].
 - left. have Run:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first
     choices initial whole rst input s0 first Initialize Eval P Trace.
   have Hot:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot _ _ _ _ _ Startup Run Logic.eq_refl.
   have [_ [_ [_ [_ PC]]]]:=first_five choices samples initial input s0 first Init Hot. exact PC.
 - have [[_ Pair]|Gap]:=successors_epc ex rs Past before (conj L0 E0);last by right.
   have Run:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Past L0 E0.
   have Clear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
     choices initial whole before _ Startup Run ltac:(destruct L0;reflexivity).
   left. apply(checked (actual choices before) Pair).
   by rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal (actual choices before)).
Qed.
End History.

Theorem generated_assert33 result :
 generated_lo_run choices samples=Some result -> event_inputs choices samples ->
 lo_assert_backend_wbu_checker_assert_64_33 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Events.
 have [initial [Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples
   choices 0%num [::lo_module_0] lo_module_0_ports lo_module_0_stmts samples result OriginalX0Assertion.x0_top_lookup Run.
 have Init:initialized choices samples initial:=Initialize.
 have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count samples.
 case Samples:(LoRunPrefixSamples.LoRunPrefixSamples.samples samples)=>[|sample tail] in Execute.
 - rewrite Samples in Count. cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute. injection Execute as Same.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase samples=LoFormalExpr.LoFormalExpr.Initial
     by unfold LoFormalCircuit.LoFormalCircuit.observation_phase;rewrite -Count.
   have [_ [_ [_ [_ PC]]]]:=initial_five choices samples initial Init.
   by rewrite Phase -Same.
 - rewrite Samples in Count. have Prefix:LoRunPrefixSamples.LoRunPrefixSamples.samples samples=(sample::tail)++[::]by rewrite Samples cats0.
   have [current [records [Execution [State Cycle]]]]:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix
     choices samples initial sample tail [::] (LoCircuit.LoCircuit.final_state result) Prefix Init Execute.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase samples=LoFormalExpr.LoFormalExpr.Cycle(cycle choices current).
   { unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Cycle. }
   have [Ready|Miss]:=point_epc initial Init current records Execution;first by rewrite Phase -State.
   exfalso. apply(event_complete choices samples Domain Events).
   apply(refine_event choices samples initial Domain Init).
   rewrite -Count. rewrite Cycle in Miss. exact Miss.
Qed.
End Run.
Print Assumptions generated_assert33.
End IMCExceptionEPCRun.
