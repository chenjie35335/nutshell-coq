From NutProof Require IMCExceptionRouting.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMWeakPCFrontier IMCPC45ObservedFormatBoundary IMStrictLinkedCheckerWindow PC45ActualEnable.
From NutProof Require IMCExceptionFaultAddressPair IMCExceptionSystemBreakRun IMCExceptionWinnerPayload IMCExceptionWinnerPageGate IMCExceptionSavedOrdinary IMCExceptionSavedTrapStep IMCExceptionEPCStep IMCExceptionReferenceStrictRun
 IMCExceptionEventPoint IMCExceptionFaultOwnerJoint IMCExceptionStatusRun IMCExceptionObservedHead IMCExceptionWinnerRows IMCExceptionRunAlternatives.
Module IMCExceptionSavedTrapJoined.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Import IMCExceptionReferenceOriginRows.IMCExceptionReferenceOriginRows.
Import IMCExceptionReferenceOriginWinning.IMCExceptionReferenceOriginWinning.
Import IMCExceptionWinnerRows.IMCExceptionWinnerRows.
Import IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.
Import IMCExceptionSystemWinners.IMCExceptionSystemWinners.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionJointIteration.IMCExceptionJointIteration.
Import IMCExceptionSavedOrdinary.IMCExceptionSavedOrdinary.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.

Definition cause_support (s:Store.t) :=
 IMCExceptionEventHistory.IMCExceptionEventHistory.synced s /\
 (Store.acc 8462%num s=[::true] -> Store.acc 8458%num s=Store.acc 8912%num s).

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Hypothesis Startup:IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole.
Hypothesis Net:IMCExceptionRouting.IMCExceptionRouting.routing choices initial whole.
Hypothesis Format:IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.observed_format choices samples initial.
Local Notation run := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).
Local Notation step := (edge choices samples initial).

(* This local decision on the actual retirement is split by the caller.
   In particular, it is not a trace-wide hypothesis about trap behavior. *)
Definition fields (ex after:point choices) op :=
 dut_selected (actual choices ex) (priority_index op) /\
 IMCExceptionFaultAddressPair.IMCExceptionFaultAddressPair.address_format (wires after) (kind op).

Definition fields_for (full:bool) (ex after:point choices) op :=
 if full then fields ex after op else dut_selected (actual choices ex) (priority_index op).
Lemma selected_fields full ex after op :
 fields_for full ex after op -> dut_selected (actual choices ex) (priority_index op) /\
 (full=true -> IMCExceptionFaultAddressPair.IMCExceptionFaultAddressPair.address_format (wires after) (kind op)).
Proof.
 case:full=>/=.
 - move=>[D F]. split;first exact D. by move=>_.
 - move=>D. split;first exact D. by move=>Impossible;discriminate Impossible.
Qed.

Theorem advance_projection (codes full:bool) ex before after records op :
 run ex records -> step ex before -> step before after -> invariant choices initial whole before ->
 projected codes full before -> wb_event before=true -> selected_fault (wires after) op ->
 fields_for full ex after op -> projected codes full after /\ cause_support(wires after).
Proof.
 move=>History [L0 E0] [L1 E1] [state Events] Pair WB [Key Cond] Field.
 have [Selected Canonical]:=selected_fields full ex after op Field.
 have BP:IMCExceptionWinnerPageGate.IMCExceptionWinnerPageGate.breakpoint_gate (wires ex) op.
 { destruct op;try exact I.
   exact(IMCExceptionSystemBreakRun.IMCExceptionSystemBreakRun.ordinary_breakpoint
     choices initial whole ex before after L0 L1 (conj Key Cond) Selected). }
 have IPF:=IMCExceptionWinnerPageGate.IMCExceptionWinnerPageGate.instruction_gate (actual choices ex) op Selected BP.
 have Past:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ History L0 E0.
 have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Past L1 E1.
 have Positive:0<cycle choices after by destruct L1;reflexivity.
 have [middle [W MW]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L0.
 have [obs [O MO]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L1.
 have [First [Live [Flush [Fault Capture]]]]:=IMCExceptionCapturedOwner.IMCExceptionCapturedOwner.recovered
   choices reset_sample initial whole Init Legal Startup ex before records History L0 WB.
 have IRQ:=IMCLegalInterruptPayloadStrictRun.IMCLegalInterruptPayloadStrictRun.raise_intr_zero
    choices reset_sample initial whole Init Legal ex records History.
 have [Core [Trap [_ [_ [_ [_ LSUPort]]]]]]:=IMCExceptionCapturedOwner.IMCExceptionCapturedOwner.ports
    choices initial whole ex before L0 ltac:(unfold wires;by rewrite IRQ) WB.
 have Reset:is_zero(Store.acc 41544%num (wires ex))=true
   by rewrite /wires (MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal (actual choices ex)).
 have Raised:is_zero(Store.acc 42680%num(wires ex))=false by rewrite Trap.
 have WClear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
   choices initial whole before _ Startup Past ltac:(destruct L0;reflexivity).
 have Clear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
   choices initial whole after _ Startup Check Positive.
 have Valid:is_zero(Store.acc 9772%num(wires after))=false.
 { unfold wires in Flush,Capture,Core|-*.
   rewrite -O (IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.commit_slot (actual choices ex) middle obs)
    W WClear Core -(IMCExceptionFaultOwnerPayload.IMCExceptionFaultOwnerPayload.flush_alias (actual choices ex)) Flush Capture.
   reflexivity. }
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
 have [events Ledger]:=DUTPMPIMCLegalStrictRun.DUTPMPIMCLegalStrictRun.strict_ledger choices initial whole ex records History.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices (cycle choices ex)
     (states choices ex) (tokens choices ex) (stores choices ex) events Ledger.
 have Idle:=DUTLSUIMCLegalIdleStrictRun.DUTLSUIMCLegalIdleStrictRun.actual_idle
     choices reset_sample initial whole Init Legal ex records History.
 have [wb_events [WBLedger _]]:=Events.
 have Address (Include:full=true) :=IMCExceptionFaultAddressPair.IMCExceptionFaultAddressPair.paired
   choices initial whole ex before after wb_events owner L0 L1 E1 Origin WBLedger
   (IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.bank _ _ _ _ state)
   Slot Idle op Fault LSUPort (conj Key Cond) ltac:(rewrite -(stage op);exact Selected) (Canonical Include).
 have Prev:forall tag,selected_tag codes full tag -> paired tag (lane_store middle)(LoCircuit.LoCircuit.next_registers(view_state middle)).
 { by rewrite W MW. }
 unfold wires in Key,Cond,Valid.
 rewrite -O in Key,Cond,Valid,Mode,Machine,Clear,NoCSR.
 unfold wires in Address. rewrite -O in Address.
 have Event:is_zero(Store.acc 14810%num (lane_store obs))=false
   by rewrite(owner_raises obs op Valid Key Cond).
 have Win:=winner (actual choices ex) obs op Selected Mode Valid Key Cond.
 have Quiet:forall i,5<i -> i<14 -> dut_selected (actual choices ex) i ->
    is_zero(Store.acc 43598%num(wires ex))=true.
 { have [Occupied _]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity
     choices (cycle choices ex) (states choices ex) (tokens choices ex)
     (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ Origin)
     _ (view_root (actual choices ex)).
   rewrite /EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in Occupied.
   unfold wires in Live. rewrite Live in Occupied.
   case ExSlot:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(tokens choices ex))=>[ex_owner|] in Occupied;
     last discriminate Occupied.
   exact(IMCExceptionWinnerPayload.IMCExceptionWinnerPayload.system_quiet (actual choices ex)
     (tokens choices ex) (stores choices ex) ex_owner Origin ExSlot Fault Idle LSUPort). }
 rewrite (stage op) in Selected.
 have Payload (Include:full=true) :=IMCExceptionWinnerPayload.IMCExceptionWinnerPayload.active
    (actual choices ex) obs (kind op) Quiet Selected Win (Address Include).
 have RReset:is_zero(Store.acc 8902%num(lane_store obs))=true
   by rewrite (ActualReferenceReset.ActualReferenceReset.reference_reset_equal obs).
 split;last first.
 { unfold wires. rewrite -O.
   have Active:Store.acc 8462%num(lane_store obs)=[::true].
   { rewrite (IMCExceptionEventDelay.IMCExceptionEventDelay.wb_to_checker (actual choices ex) middle obs)
       W WClear. unfold wb_event,wires in WB. by rewrite WB. }
   split.
   - exact(IMCExceptionEventHistory.IMCExceptionEventHistory.active obs Active Valid
       (owner_raises obs op Valid Key Cond)).
   - move=>_. have Commit:=IMCExceptionEventPoint.IMCExceptionEventPoint.actual_commit (actual choices ex) middle obs Valid.
     have [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Code]]]]]]]]]]]:=
       IMCExceptionFaultOwnerJoint.IMCExceptionFaultOwnerJoint.committed_sync (actual choices ex) middle obs
        Commit Active ltac:(by rewrite IRQ).
     rewrite Code. exact(proj1(IMCExceptionWinningCause.IMCExceptionWinningCause.agreement
        (actual choices ex) obs (kind op) Valid Event Machine RV64 Win)). }
 intros tag Needed. rewrite -O -MO. destruct tag as [k|k].
 - destruct k.
   + have CanonicalPC:=Good (PC45ActualEnable.PC45ActualEnable.actual_enable obs Valid Clear).
     have Equal:=(proj2(IMWeakPCFrontier.IMWeakPCFrontier.observed_match_iff_canonical
       choices _ _ _ _ _ _ _ middle obs (tokens choices before) owner Low Owner)) CanonicalPC.
     exact((proj2(IMCExceptionEPCStep.IMCExceptionEPCStep.trapping (actual choices ex) middle obs
       Capture Reset Raised Nondeleg IRQ Clear Valid Event Machine RV64)) Equal).
   + exact(IMCExceptionSavedTrapStep.IMCExceptionSavedTrapStep.trapping (actual choices ex) middle obs
       (kind op) Reset Raised Nondeleg IRQ Clear Valid Event Machine RV64 Win).
 - exact(IMCExceptionTvalStep.IMCExceptionTvalStep.machine (actual choices ex) middle obs
    (fun k=>Prev(Tval k) Needed) Reset Base NoPF Nondeleg RReset IRQ Raised Valid Event Machine RV64 (NoCSR Valid) (Payload Needed) k).
Qed.
Theorem advance (full:bool) ex before after records op :
 run ex records -> step ex before -> step before after -> invariant choices initial whole before ->
 saved_for full before -> wb_event before=true -> selected_fault (wires after) op ->
 fields_for full ex after op -> saved_for full after /\ cause_support(wires after).
Proof. exact(advance_projection true full ex before after records op). Qed.
End Run.
End IMCExceptionSavedTrapJoined.
