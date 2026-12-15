From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCLegalInterruptPayloadStrictRun MisaReferenceModeInvariant
 ReferenceSoftwareCSRIMCLegalStrictRun ReferenceSupervisorCSRIMCLegalZeroStep.
From NutProof Require IMCExceptionTerminalEvents IMCExceptionReferenceStrictRun
 IMCExceptionWinnerRows IMCExceptionFaultOwnerJoint.
Module IMCExceptionTerminalCause.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionDUTOnly.IMCExceptionDUTOnly.
Import IMCExceptionTerminalOrdinary.IMCExceptionTerminalOrdinary.
Import IMCExceptionTerminalQuiet.IMCExceptionTerminalQuiet.
Import IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.
Import IMCExceptionTerminalEvents.IMCExceptionTerminalEvents.
Local Opaque lo_module_0_stmts Store.acc TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.

(* Only the owner of the final comparison needs to select the same cause.
   The two address sums need only fail their own alignment tests. No
   equality of addresses, operands, event words or PC is a premise. *)
Definition cause_row d r :=
 quiet_row d r \/ (terminal_ordinary d r /\ is_zero(Store.acc 41530%num d)=true).
Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)whole.
Let bound:=Nat.pred(LoFormalCircuit.LoFormalCircuit.input_count samples).
Definition cause_input :=
 forall initial,terminal_init choices samples initial ->
 forall ex before after records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 terminal_edge choices samples initial ex before ->terminal_edge choices samples initial before after ->
 cycle choices after=bound ->
 is_zero(Store.acc 9772%num(wires after))=false -> cause_row (wires ex)(wires after).
Lemma cause_sufficient : cause_input -> terminal_input choices samples.
Proof.
 intros Policy initial Init ex before after records Past A B Final Valid.
 have [Quiet|[SystemOrMemory _]]:=Policy initial Init ex before after records Past A B Final Valid.
 - by left.
 - by right;right.
Qed.

Hypothesis Supported:supported_run choices samples.
Hypothesis Last:cause_input.

Lemma window initial ex before after records :
 terminal_init choices samples initial ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 terminal_edge choices samples initial ex before ->terminal_edge choices samples initial before after ->
 cycle choices after=bound ->
 lo_assert_backend_wbu_checker_assert_89_8 choices
  (LoFormalExpr.LoFormalExpr.Cycle(cycle choices after))(states choices after).
Proof.
 move=>Init Run [L0 E0] [L1 E1] Final.
 case Valid:(is_zero(Store.acc 9772%num(wires after))).
 - have Sync:=IMCExceptionTerminalEvents.IMCExceptionTerminalEvents.invalid
      choices samples Supported initial ex before after records Init Run (conj L0 E0)(conj L1 E1) Valid.
   apply(IMCExceptionSyncedEvents.IMCExceptionSyncedEvents.payload (actual choices after) Sync
      IMCExceptionEventCases.IMCExceptionEventCases.Cause8).
   move=>_ _ On _. unfold wires in Valid. by rewrite Valid in On.
 have [Legal Startup]:=Supported initial Init.
 destruct(Last initial Init ex before after records Run (conj L0 E0)(conj L1 E1) Final Valid)
   as [Ordinary|[Active Access]].
 - have [Sync Off]:=quiet_result choices samples initial Init Legal Startup
      ex before after records Run (conj L0 E0)(conj L1 E1) Valid Ordinary.
   apply(IMCExceptionSyncedEvents.IMCExceptionSyncedEvents.payload (actual choices after) Sync
      IMCExceptionEventCases.IMCExceptionEventCases.Cause8).
   move=>_ _ _ On. unfold wires in Off. by rewrite Off in On.
 have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run L0 E0.
 have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ WB L1 E1.
 have Positive:0<cycle choices after by destruct L1;reflexivity.
 have Mode:=IMCExceptionStatusRun.IMCExceptionStatusRun.reference_machine
    choices samples initial Init Legal Startup after _ Check Positive.
 have [Fired [_ Decision]]:=terminal_decision choices samples initial Init Legal Startup
    ex before after records Run L0 L1 Mode Valid Active.
 have [op [[Key Cond] Selected]]:=Decision Access.
 have Medeleg:=ReferenceSoftwareCSRIMCLegalStrictRun.ReferenceSoftwareCSRIMCLegalStrictRun.actual_zero
    choices reset_sample initial whole Init Legal after _ Check DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg.
 have Machine:=ReferenceSupervisorCSRIMCLegalZeroStep.ReferenceSupervisorCSRIMCLegalZeroStep.delegation_zero
    (actual choices after) Medeleg.
 have XLEN:=IMCExceptionReferenceStrictRun.IMCExceptionReferenceStrictRun.xlen_after_startup
    choices initial whole Startup after _ Check Positive.
 have RV64:Store.acc 14551%num(lane_store(actual choices after))=from_nat 8 64.
 { rewrite MisaReferenceModeInvariant.MisaReferenceModeInvariant.actual_value XLEN. reflexivity. }
 have [Code _]:=IMCExceptionWinnerRows.IMCExceptionWinnerRows.observed_code
    (actual choices ex) (actual choices after) op Selected Mode Valid Key Cond Machine RV64.
 have IRQ:=IMCLegalInterruptPayloadStrictRun.IMCLegalInterruptPayloadStrictRun.raise_intr_zero
    choices reset_sample initial whole Init Legal ex records Run.
 have [middle [obs [_ O]]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.two_views _ _ _ _ _ _ L0 L1.
 unfold wires in Valid,Fired. rewrite -O in Valid,Fired.
 have Commit:=IMCExceptionSystemSlot.IMCExceptionSystemSlot.actual_commit (actual choices ex) middle obs Valid.
 have [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Word]]]]]]]]]]]:=
    IMCExceptionFaultOwnerJoint.IMCExceptionFaultOwnerJoint.committed_sync (actual choices ex) middle obs
       Commit Fired ltac:(by rewrite IRQ).
 rewrite O in Word.
 apply(IMCExceptionEventComparison.IMCExceptionEventComparison.original_from_enabled
      (actual choices after) IMCExceptionEventComparison.IMCExceptionEventComparison.Cause).
 move=>_. exact(Logic.eq_trans Word Code).
Qed.

Theorem generated_cause result :
 generated_lo_run choices samples=Some result ->
 lo_assert_backend_wbu_checker_assert_89_8 choices
    (LoFormalCircuit.LoFormalCircuit.observation_phase samples) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run.
 exact(generated_from_window choices samples Supported
    (lo_assert_backend_wbu_checker_assert_89_8 choices) (fun _ _ H=>proj2 H) window result Run).
Qed.
End Run.
End IMCExceptionTerminalCause.
