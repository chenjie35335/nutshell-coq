From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require MTrapCSRAssertionInitial EXMemoryReportExecutionAncestorFacts
 IMCLegalInterruptPayloadStrictRun MisaReferenceModeInvariant SupervisorDelegationIMCLegalZero
 ReferenceSoftwareCSRIMCLegalStrictRun ReferenceSupervisorCSRIMCLegalZeroStep.
From NutProof Require IMCExceptionPairedSuffix IMCExceptionZeroTvalRef IMCExceptionZeroTvalRefRows
 IMCExceptionZeroTvalDUT IMCExceptionTerminalCause IMCExceptionSavedTrapStep
 IMCExceptionSavedStartup IMCExceptionSavedOrdinary IMCExceptionEventDelay.
Module IMCExceptionCauseSuffix.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionDUTOnly.IMCExceptionDUTOnly.
Import IMCExceptionTerminalOrdinary.IMCExceptionTerminalOrdinary.
Import IMCExceptionTerminalQuiet.IMCExceptionTerminalQuiet.
Import IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.
Import IMCExceptionTerminalEvents.IMCExceptionTerminalEvents.
Import IMCExceptionSavedTrapStep.IMCExceptionSavedTrapStep.
Import IMCExceptionPairedSuffix.IMCExceptionPairedSuffix.
Import IMCExceptionZeroTvalDUT.IMCExceptionZeroTvalDUT.
Local Notation mtval_tag := IMCExceptionZeroTvalRef.IMCExceptionZeroTvalRef.tag.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Local Opaque lo_module_0_stmts Store.acc TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Let bound:=Nat.pred(LoFormalCircuit.LoFormalCircuit.input_count samples).

(* The two columns are independent. The cause policy includes misaligned
   ordinary memory and checks the access bit. The zero MTVAL policy
   includes masked system instructions and the compressed exception
   cases whose actual reference cause is 2. *)
Definition cause_overwrite (d r:Store.t) :=
 terminal_ordinary d r /\ is_zero(Store.acc 41530%num d)=true.
Definition suffix_input := scope choices samples cause_overwrite.
Definition zero_input := scope choices samples zero_row.
Definition target (mtval:bool) := if mtval then mtval_tag else tag.
Definition raw (mtval:bool) := if mtval then zero_row else cause_overwrite.

(* The simpler all-owner policy is sufficient. It is never required
   in addition to a suffix. Empty slots need no instruction condition. *)
Lemma from_rows :
 (forall initial,terminal_init choices samples initial ->
  forall ex before after records,
  LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
  terminal_edge choices samples initial ex before -> terminal_edge choices samples initial before after ->
  0<cycle choices ex -> Nat.le (cycle choices after) bound ->
  is_zero(Store.acc 9772%num(wires after))=false ->
  IMCExceptionTerminalCause.IMCExceptionTerminalCause.cause_row (wires ex) (wires after)) ->
 suffix_input.
Proof.
 move=>Rows initial Init. exists 0. split;first exact(Nat.le_0_l _).
 move=>ex before after records Run E0 E1 Positive _ Last.
 unfold row. cbv zeta. case Valid:(is_zero(Store.acc 9772%num(wires after))).
 - left. split;first exact(Nat.le_0_l _). by move=>Bad;discriminate Bad.
 - destruct(Rows initial Init ex before after records Run E0 E1 Positive Last Valid)as [Quiet|Overwrite].
   + left. split;first exact(Nat.le_0_l _). by move=>_.
   + right. exact(conj Logic.eq_refl Overwrite).
Qed.

Hypothesis Supported:supported_run choices samples.
Lemma advance mtval : advances choices samples (target mtval) (raw mtval).
Proof.
 move=>initial cut Init ex before after records Run [L0 E0] [L1 E1] Live Prev Branch.
 have [Legal Startup]:=Supported initial Init.
 have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run L0 E0.
 have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ WB L1 E1.
 have Positive:0<cycle choices after by destruct L1;reflexivity.
 have Clear1:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
    choices initial whole before _ Startup WB ltac:(destruct L0;reflexivity).
 have Clear2:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
    choices initial whole after _ Startup Check Positive.
 have [middle [M MW]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L0.
 have [obs [O MO]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L1.
 unfold held. cbv zeta. rewrite -O -MO.
 have Clear0:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
    choices initial whole ex records Startup Run Live.
 have Reset:is_zero(Store.acc 41544%num(wires ex))=true
   by rewrite /wires (MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal (actual choices ex)).
 have RReset:is_zero(Store.acc 8902%num(wires after))=true
   by rewrite /wires (ActualReferenceReset.ActualReferenceReset.reference_reset_equal (actual choices after)).
 have Delay:Store.acc 8462%num(wires after)=[::~~is_zero(Store.acc 42680%num(wires ex))].
 { rewrite /wires -O (IMCExceptionEventDelay.IMCExceptionEventDelay.wb_to_checker (actual choices ex) middle obs)
      (IMCExceptionEventDelay.IMCExceptionEventDelay.wb_select (actual choices ex) middle Clear0) M Clear1.
   reflexivity. }
 destruct Branch as [[Earlier Carry]|[Valid Active]].
 - have [Sync Quiet]:IMCExceptionEventHistory.IMCExceptionEventHistory.synced(wires after) /\
     (is_zero(Store.acc 9772%num(wires after))=false -> is_zero(Store.acc 14810%num(wires after))=true).
   { case Valid:(is_zero(Store.acc 9772%num(wires after))).
     - split;last by move=>Bad;discriminate Bad.
       exact(IMCExceptionTerminalEvents.IMCExceptionTerminalEvents.invalid
         choices samples Supported initial ex before after records Init Run (conj L0 E0)(conj L1 E1) Valid).
     - have [Same Off]:=quiet_result choices samples initial Init Legal Startup
         ex before after records Run (conj L0 E0)(conj L1 E1) Valid (Carry Valid).
       split;first exact Same. by move=>_. }
   have NoTrap:is_zero(Store.acc 42680%num(wires ex))=true.
   { have Off:=Sync RReset. rewrite Delay in Off.
     case Fault:(is_zero(Store.acc 42680%num(wires ex)));first reflexivity.
     rewrite Fault in Off.
     case V:(is_zero(Store.acc 9772%num(wires after))) in Off;first discriminate Off.
     rewrite (Quiet V) in Off. discriminate Off. }
   have [Base _]:=IMCExceptionSavedOrdinary.IMCExceptionSavedOrdinary.legal_ports
      choices samples initial Init Legal ex records Run.
   have [_ NoCSR]:=IMCExceptionSavedOrdinary.IMCExceptionSavedOrdinary.legal_ports
      choices samples initial Init Legal after _ Check.
   have Old:paired (target mtval) (lane_store middle) (LoCircuit.LoCircuit.next_registers(view_state middle)).
   { rewrite M MW. exact(Prev Earlier). }
   have Normal:IMCExceptionReferenceHold.IMCExceptionReferenceHold.ordinary (lane_store obs).
   { rewrite O. move=>Valid. exact(conj(Quiet Valid)(NoCSR Valid)). }
   unfold wires in RReset. rewrite -O in RReset.
   destruct mtval;last exact(regular (actual choices ex) middle obs Old Reset NoTrap Base RReset Normal).
   have NoDelay:~~is_zero(Store.acc 41924%num(lane_store middle))=false.
   { rewrite (IMCExceptionEventDelay.IMCExceptionEventDelay.wb_select (actual choices ex) middle Clear0).
     unfold wires in NoTrap. by rewrite NoTrap. }
   have NoPF:=IMCExceptionPageGates.IMCExceptionPageGates.ordinary_page_gate
      choices reset_sample initial whole Init Legal ex records _ _ _ middle Run Clear0 NoDelay.
   have Idle:=DUTLSUIMCLegalIdleStrictRun.DUTLSUIMCLegalIdleStrictRun.actual_idle
      choices reset_sample initial whole Init Legal ex records Run.
   have NoMis:=IMCExceptionMisalignmentGate.IMCExceptionMisalignmentGate.trap_clear_misalignment_clear
      (actual choices ex) Idle NoTrap.
   exact(IMCExceptionZeroTvalRef.IMCExceptionZeroTvalRef.regular (actual choices ex) middle obs
      Old Reset NoTrap Base NoPF NoMis RReset Normal).
 - have Mode:=IMCExceptionStatusRun.IMCExceptionStatusRun.reference_machine
     choices samples initial Init Legal Startup after _ Check Positive.
   have FiredTrap:Store.acc 8462%num(wires after)=[::true] ->
        is_zero(Store.acc 42680%num(wires ex))=false.
   { rewrite Delay. case Fault:(is_zero(Store.acc 42680%num(wires ex)));last by move=>_.
     by move=>Bad;discriminate Bad. }
   have Nondeleg:=SupervisorDelegationIMCLegalZero.SupervisorDelegationIMCLegalZero.actual_imc_deleg_s_zero
     choices reset_sample initial whole Init Legal ex records Run.
   have IRQ:=IMCLegalInterruptPayloadStrictRun.IMCLegalInterruptPayloadStrictRun.raise_intr_zero
     choices reset_sample initial whole Init Legal ex records Run.
   have Medeleg:=ReferenceSoftwareCSRIMCLegalStrictRun.ReferenceSoftwareCSRIMCLegalStrictRun.actual_zero
     choices reset_sample initial whole Init Legal after _ Check DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg.
   have Machine:=ReferenceSupervisorCSRIMCLegalZeroStep.ReferenceSupervisorCSRIMCLegalZeroStep.delegation_zero
     (actual choices after) Medeleg.
   have XLEN:=IMCExceptionReferenceStrictRun.IMCExceptionReferenceStrictRun.xlen_after_startup
     choices initial whole Startup after _ Check Positive.
   have RV64:Store.acc 14551%num(lane_store(actual choices after))=from_nat 8 64.
   { rewrite MisaReferenceModeInvariant.MisaReferenceModeInvariant.actual_value XLEN. reflexivity. }
   destruct mtval.
   + have [Fired [NoMis NoPF]]:=IMCExceptionZeroTvalDUT.IMCExceptionZeroTvalDUT.active
       choices samples initial Init Legal Startup ex before after records Run (conj L0 E0) (conj L1 E1) Live Valid Active.
     have [Raised Code]:=IMCExceptionZeroTvalRefRows.IMCExceptionZeroTvalRefRows.row_event
       (actual choices after) (wires ex) Mode Valid Active.
     unfold wires in RReset,Valid.
     rewrite -O in RReset,Valid,Raised,Machine,RV64,Code.
     exact(IMCExceptionZeroTvalRef.IMCExceptionZeroTvalRef.zero_update (actual choices ex) middle obs
       Reset Nondeleg IRQ (FiredTrap Fired) NoPF NoMis RReset Valid ltac:(by rewrite Raised) Machine RV64 Code).
   + destruct Active as [Ordinary Access].
     have [Fired [Raised Decision]]:=terminal_decision choices samples initial Init Legal Startup
       ex before after records Run L0 L1 Mode Valid Ordinary.
     have [op [[Key Cond] Selected]]:=Decision Access.
     unfold wires in Key,Cond,Valid,Raised.
     rewrite -O in Key,Cond,Valid,Raised,Mode,Machine,Clear2,RV64.
     have Win:=IMCExceptionWinnerRows.IMCExceptionWinnerRows.winner (actual choices ex) obs op
       Selected Mode Valid Key Cond.
     exact(trapping (actual choices ex) middle obs (IMCExceptionWinnerRows.IMCExceptionWinnerRows.kind op)
       Reset (FiredTrap Fired) Nondeleg IRQ Clear2 Valid ltac:(by rewrite Raised) Machine RV64 Win).
Qed.

Lemma reading mtval : reads choices (target mtval).
Proof.
 move=>p Pair Clear. destruct mtval.
 - exact(IMCExceptionZeroTvalRef.IMCExceptionZeroTvalRef.checked (actual choices p) Pair Clear).
 - exact(checked (actual choices p) Pair Clear).
Qed.

Theorem generated_mcause result :
 generated_lo_run choices samples=Some result -> suffix_input ->
 lo_assert_backend_wbu_checker_assert_65_32 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 exact(generated choices samples (target false) (raw false) Supported
   (advance false) (reading false) result).
Qed.
Theorem generated_zero_mtval result :
 generated_lo_run choices samples=Some result -> zero_input ->
 lo_assert_backend_wbu_checker_assert_66_31 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 exact(generated choices samples (target true) (raw true) Supported
   (advance true) (reading true) result).
Qed.
End Run.
Print Assumptions from_rows.
Print Assumptions generated_mcause.
Print Assumptions generated_zero_mtval.
End IMCExceptionCauseSuffix.
