From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCLegalInterruptPayloadStrictRun MisaReferenceModeInvariant
 SupervisorDelegationIMCLegalZero ReferenceSoftwareCSRIMCLegalStrictRun ReferenceSupervisorCSRIMCLegalZeroStep.
From NutProof Require IMCExceptionCauseSuffix IMCExceptionX0Memory IMCExceptionX0Update.

Module IMCExceptionX0Suffix.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionDUTOnly.IMCExceptionDUTOnly.
Import IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.
Import IMCExceptionTerminalEvents.IMCExceptionTerminalEvents.
Import IMCExceptionPairedSuffix.IMCExceptionPairedSuffix.
Import IMCExceptionZeroTvalDUT.IMCExceptionZeroTvalDUT.
Import IMCExceptionX0Memory.IMCExceptionX0Memory.
Local Notation tag := IMCExceptionZeroTvalRef.IMCExceptionZeroTvalRef.tag.
Local Opaque lo_module_0_stmts Store.acc TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.

(* Both overwrite classes can appear in any order inside a suffix. A
   suffix beginning after startup must still include a real first write. *)
Definition overwrite (d r:Store.t):=zero_row d r \/ memory_row d r.
Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Definition x0_input := scope choices samples overwrite.

Lemma from_zero :
 IMCExceptionCauseSuffix.IMCExceptionCauseSuffix.zero_input choices samples -> x0_input.
Proof.
 move=>Policy initial Init.
 have [cut [Bound Suffix]]:=Policy initial Init. exists cut. split;first exact Bound.
 move=>ex before after records Run A B Live Beyond Last.
 destruct (Suffix ex before after records Run A B Live Beyond Last) as [Keep|[Valid Zero]].
 - by left.
 - right. exact(conj Valid (or_introl Zero)).
Qed.

Hypothesis Supported:supported_run choices samples.
Lemma advance : advances choices samples tag overwrite.
Proof.
 move=>initial cut Init ex before after records Run A B Live Prev Branch.
 have Old:advances choices samples tag zero_row:=
   IMCExceptionCauseSuffix.IMCExceptionCauseSuffix.advance choices samples Supported true.
 destruct Branch as [Carry|[Valid [Zero|Memory]]].
 - exact(Old initial cut Init ex before after records Run A B Live Prev (or_introl Carry)).
 - exact(Old initial cut Init ex before after records Run A B Live Prev (or_intror (conj Valid Zero))).
 have [Legal Startup]:=Supported initial Init.
 destruct A as [L0 E0]. destruct B as [L1 E1].
 have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run L0 E0.
 have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ WB L1 E1.
 have Positive:0<cycle choices after by destruct L1;reflexivity.
 have [middle _]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L0.
 have [obs [O MO]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L1.
 unfold held. cbv zeta. rewrite -O -MO.
 have Clear0:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
   choices initial whole ex records Startup Run Live.
 have Clear2:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
   choices initial whole after _ Startup Check Positive.
 have Reset:is_zero(Store.acc 41544%num(wires ex))=true
   by rewrite /wires (MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal (actual choices ex)).
 have RReset:is_zero(Store.acc 8902%num(wires after))=true
   by rewrite /wires (ActualReferenceReset.ActualReferenceReset.reference_reset_equal (actual choices after)).
 have Mode:=IMCExceptionStatusRun.IMCExceptionStatusRun.reference_machine
   choices samples initial Init Legal Startup after _ Check Positive.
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
 have [Instr _]:=IMCExceptionAccessTvalRun.IMCExceptionAccessTvalRun.active_inputs
   choices samples initial Init ex before after records Run L0 L1 Valid.
 have NoPF:=IMCExceptionPageGates.IMCExceptionPageGates.page_gate
   choices reset_sample initial whole Init Legal ex records Run Instr.
 have [Trap [Mis [Event [store [Code Fields]]]]]:=IMCExceptionX0Memory.IMCExceptionX0Memory.payload
   choices samples initial Init Legal ex before after records Run (conj L0 E0) (conj L1 E1)
   Mode Valid Machine RV64 Memory.
 unfold wires in RReset,Valid,Event,Code,Fields.
 rewrite -O in RReset,Valid,Event,Code,Fields,Machine,RV64.
 exact(IMCExceptionX0Update.IMCExceptionX0Update.write (actual choices ex) middle obs store
   Reset Nondeleg IRQ Trap NoPF Mis RReset Valid Event Machine RV64 Code Fields).
Qed.

Theorem generated_mtval result :
 generated_lo_run choices samples=Some result -> x0_input ->
 lo_assert_backend_wbu_checker_assert_66_31 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 exact(generated choices samples tag overwrite Supported advance
   (IMCExceptionCauseSuffix.IMCExceptionCauseSuffix.reading choices true) result).
Qed.
End Run.
End IMCExceptionX0Suffix.
