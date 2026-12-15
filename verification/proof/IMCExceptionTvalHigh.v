From NutProof Require IMCExceptionRouting.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMStrictLinkedCheckerWindow.
From NutProof Require IMCExceptionSavedOrdinary IMCExceptionStatusRun IMCExceptionReferenceStrictRun
 IMCExceptionReferenceSystemTval IMCExceptionAccessTvalRun
 IMCExceptionCapturedOwner IMCExceptionOwnerDecision IMCExceptionJointIteration.
Module IMCExceptionTvalHigh.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Import IMCExceptionReferenceOriginRows.IMCExceptionReferenceOriginRows.
Import IMCExceptionReferenceOriginWinning.IMCExceptionReferenceOriginWinning.
Import IMCExceptionSystemEvent.IMCExceptionSystemEvent.
Import IMCExceptionTvalObservation.IMCExceptionTvalObservation.
Import IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionJointIteration.IMCExceptionJointIteration.
Import IMCExceptionSavedOrdinary.IMCExceptionSavedOrdinary.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.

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

(* An instruction access fault masks a system instruction in the DUT.
   Its selected exception code may differ from the reference code.
   This transition computes both MTVALs and retains the prior STVALs. *)
Theorem advance ex before after records call :
 run ex records -> step ex before -> step before after ->
 tvals before -> wb_event before=true ->
 selected_fault (wires after) (system_instruction call) ->
 is_zero(Store.acc 41530%num(wires ex))=false -> tvals after.
Proof.
 move=>History [L0 E0] [L1 E1] Pair WB [Key Cond] Access.
 have [Valid _]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw
   (actual choices after) (system_instruction call) Key.
 have [IPF Dispatch]:=IMCExceptionAccessTvalRun.IMCExceptionAccessTvalRun.active_inputs
   choices samples initial Init ex before after records History L0 L1 Valid.
 have Past:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ History L0 E0.
 have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Past L1 E1.
 have Positive:0<cycle choices after by destruct L1;reflexivity.
 have [middle [W MW]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L0.
 have [obs [O MO]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L1.
 have IRQ:=IMCLegalInterruptPayloadStrictRun.IMCLegalInterruptPayloadStrictRun.raise_intr_zero
    choices reset_sample initial whole Init Legal ex records History.
 have [Core [Trap [_ [_ [_ [_ LSUPort]]]]]]:=IMCExceptionCapturedOwner.IMCExceptionCapturedOwner.ports
    choices initial whole ex before L0 ltac:(unfold wires;by rewrite IRQ) WB.
 have Reset:is_zero(Store.acc 41544%num (wires ex))=true
   by rewrite /wires (MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal (actual choices ex)).
 have Raised:is_zero(Store.acc 42680%num(wires ex))=false by rewrite Trap.
 have Clear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
   choices initial whole after _ Startup Check Positive.
 have Mode:=IMCExceptionStatusRun.IMCExceptionStatusRun.reference_machine
   choices samples initial Init Legal Startup after _ Check Positive.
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
 have [Base _]:=legal_ports choices samples initial Init Legal ex records History.
 have [_ NoCSR]:=legal_ports choices samples initial Init Legal after _ Check.
 have NoPF:=IMCExceptionPageGates.IMCExceptionPageGates.page_gate
   choices reset_sample initial whole Init Legal ex records History IPF.
 have Idle:=DUTLSUIMCLegalIdleStrictRun.DUTLSUIMCLegalIdleStrictRun.actual_idle
     choices reset_sample initial whole Init Legal ex records History.
 have NoMis:=Dispatch Access Idle LSUPort.
 have Prev:tval_pair middle.
 { unfold tval_pair. rewrite W MW. exact(from_tvals before Pair). }
 have RefReset:is_zero(Store.acc 8902%num(lane_store obs))=true
   by rewrite (ActualReferenceReset.ActualReferenceReset.reference_reset_equal obs) O.
 unfold wires in Key,Cond.
 rewrite -O in Key,Cond,Valid,Mode,Machine,NoCSR.
 have Event:is_zero(Store.acc 14810%num(lane_store obs))=false
   by rewrite(owner_raises obs (system_instruction call) Valid Key Cond).
 have Code:=IMCExceptionReferenceSystemTval.IMCExceptionReferenceSystemTval.system_cause
   obs call Mode Valid Key.
 have Payload:IMCExceptionTvalStep.IMCExceptionTvalStep.payload_condition (actual choices ex) obs.
 { left. split;first exact NoMis.
   right. destruct call;[right|left];exact Code. }
 apply to_tvals. unfold tval_pair. rewrite -O -MO.
 exact(IMCExceptionTvalStep.IMCExceptionTvalStep.machine (actual choices ex) middle obs
   Prev Reset Base NoPF Nondeleg RefReset IRQ Raised Valid Event Machine RV64 (NoCSR Valid) Payload).
Qed.
End Run.
Print Assumptions advance.
End IMCExceptionTvalHigh.
