From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceFrontendIMCLegalCSRChoice
 ReferenceFrontendIMCLegalReturnExclusion ReferenceSupervisorCSRIMCLegalZeroStep
 IMStartupResetExecutionDomain CSRResetBubbles MscratchPhaseControl MscratchPrivilegeRegisterBindings
 MstatusOldStateHistory MstatusRetiming
 CheckerValidInitialization PipelineResetCoherence GeneralCommitObservation.
From NutProof Require IMCExceptionStatusNext IMCExceptionReferenceMode IMCExceptionOtherControls.
From NutProof Require IMCExceptionCSRRun IMCExceptionInstructionRun.
From NutProof Require IMCExceptionCSRChecks.
Module IMCExceptionStatusRun.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionStatusEntry.IMCExceptionStatusEntry.
Import IMCExceptionStatusNext.IMCExceptionStatusNext.
Import MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.

(* Architectural state following any execution edge, including cycle zero.
   Formal Initial still has zero registers. *)
Definition fixed (s:Store.t) :=
 Store.acc 41960%num s=[::true;true] /\ Store.acc 9625%num s=[::true;true] /\
 Store.acc 41901%num s=reset_word /\ Store.acc 9687%num s=reset_word.

Lemma fixed_carry {choices p0 p1 older i0 s0 i1 s1}
 (v0:edge_view choices p0 older i0 s0) (v1:edge_view choices p1 s0 i1 s1) :
 fixed (LoCircuit.LoCircuit.next_registers (view_state v0)) -> fixed (lane_store v1).
Proof.
 have DMode:=lane_current_carry v1 41960%num 2 41545%num privilege_decl_prefix privilege_decl_suffix
   (view_state v0) (view_root v0) privilege_decl_split privilege_decl_after pending_frame.
 have RMode:=IMCExceptionReferenceMode.IMCExceptionReferenceMode.adjacent _ _ _ _ _ _ _ _ v0 v1.
 have [DStatus _]:=MstatusRetiming.MstatusRetiming.adjacent_carry _ _ _ _ _ _ _ _ v0 v1.
 have RStatus:=MstatusOldStateHistory.MstatusOldStateHistory.reference_adjacent_carry _ _ _ _ _ _ _ _ v0 v1.
 change (Store.acc 41901%num (lane_store v1)=Store.acc 41901%num
   (LoCircuit.LoCircuit.next_registers (view_state v0))) in DStatus.
 change (Store.acc 9687%num (lane_store v1)=Store.acc 9687%num
   (LoCircuit.LoCircuit.next_registers (view_state v0))) in RStatus.
 unfold fixed. by rewrite DMode RMode DStatus RStatus.
Qed.

Lemma previous_reset_clear choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(current:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store current))=false ->is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true.
Proof.
 move=>Valid. case Reset:(is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store before)));first reflexivity.
 have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices p0 older i0 s0 before.
 have ResetChecker:is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=false.
 { rewrite CheckerReset -(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal before). exact Reset. }
 have Bubble:=GeneralCommitObservation.reference_valid_two_views_reset choices p0 p1 older i0 s0 i1 s1 before current ResetChecker.
 rewrite Bubble in Valid. discriminate Valid.
Qed.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] (head (LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole)
 true=Some initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Hypothesis Startup:IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole.

Lemma advance current records :
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 let view:=actual choices current in let s:=lane_store view in
 (is_zero (Store.acc 41544%num s)=true -> fixed s) ->
 fixed (LoCircuit.LoCircuit.next_registers (view_state view)).
Proof.
 move=>Run view s Old.
 have Nondelegated:=IMCExceptionCSRRun.IMCExceptionCSRRun.actual_imc_deleg_s_zero
   choices _ initial whole Init Legal current records Run.
 have Other:=IMCExceptionOtherControls.IMCExceptionOtherControls.other_controls
   choices samples initial current records Init Legal Run.
 have Medeleg:=IMCExceptionCSRRun.IMCExceptionCSRRun.reference_zero
   choices _ initial whole Init Legal current records Run DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg.
 have RMachine:=ReferenceSupervisorCSRIMCLegalZeroStep.ReferenceSupervisorCSRIMCLegalZeroStep.delegation_zero
   view Medeleg.
 have [_ IM]:=IMCExceptionInstructionRun.IMCExceptionInstructionRun.valid_imc_at_point
   choices _ initial whole Init Legal current records Run.
 have Ret: is_zero (Store.acc 9772%num s)=false ->
   is_zero (Store.acc 20870%num s)=true /\ is_zero (Store.acc 21070%num s)=true.
 { move=>Valid. exact(ReferenceFrontendIMCLegalReturnExclusion.ReferenceFrontendIMCLegalReturnExclusion.no_returns
     view (IM Valid) Valid). }
 have RS:is_zero (Store.acc 8902%num s)=true -> fixed s.
 { move=>Clear. apply Old. unfold s in Clear |- *.
   by rewrite (CSRResetBubbles.CSRResetBubbles.resets_equal view) in Clear. }
 split.
 { apply (IMCExceptionStatusNext.IMCExceptionDUTMode.next_policy view). move=>Reset.
   split;first by move=>_;exact Nondelegated.
   move=>Normal. exact(conj (proj1 (Old Reset)) (Other Reset Normal)). }
 split.
 { rewrite (IMCExceptionReferenceMode.IMCExceptionReferenceMode.next_policy view
     ltac:(move=>_ Valid _;exact(Ret Valid)) ltac:(move=>_ _ _;exact RMachine)).
   unfold s in RS. case Reset:(is_zero (Store.acc 8902%num (lane_store view)));last reflexivity.
   have [_ [RMode _]]:=RS Reset. rewrite RMode.
   case:(is_zero (Store.acc 9772%num (lane_store view)));first reflexivity.
   case:(is_zero (Store.acc 14810%num (lane_store view)));reflexivity. }
 split.
 - apply (dut_status_next view). move=>Reset.
   have [DMode [_ [DStatus _]]]:=Old Reset.
   split;first exact DStatus.
   split;last exact (Other Reset). move=>_. exact(conj DMode Nondelegated).
 - apply (reference_status_next view). move=>Reset.
   have [_ [RMode [_ RStatus]]]:=RS Reset.
   split;first exact RStatus. move=>Valid. split.
   + move=>_. split;last exact RMachine.
     unfold s in RMode. rewrite (IMCExceptionReferenceMode.IMCExceptionReferenceMode.current_mode view) RMode.
     reflexivity.
   + move=>_.
     have CSR:=ReferenceFrontendIMCLegalCSRChoice.ReferenceFrontendIMCLegalCSRChoice.decoded_no_csr view
       (ReferenceFrontendIMCLegalCSRChoice.ReferenceFrontendIMCLegalCSRChoice.decoded_imc view (IM Valid) Valid).
     have [C6 [C5 [C4 [C3 [C2 C1]]]]]:=CSR.
     exact(conj C1 (conj C2 (conj C3 (conj C4 (conj C5 (conj C6 (Ret Valid))))))).
Qed.

Theorem current_fixed current records :
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero (Store.acc 41544%num (lane_store (actual choices current)))=true ->
 fixed (lane_store (actual choices current)).
Proof.
 move=>Run. have Protocol:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_core_word
   choices initial whole current records Startup Run.
 move: Protocol. induction Run as[reset_inputs i st view Begin Eval Prefix Trace|before after records Past IH Link Eval].
 - move=>Protocol. cbn [point_of actual cycle] in Protocol |- *. move=>Clear.
   rewrite (MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal view) Protocol in Clear. discriminate Clear.
 - move=>_. have PrevProtocol:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_core_word
     choices initial whole before records Startup Past.
   have Previous:=advance before records Past (IH PrevProtocol).
   destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   move=>_. exact(fixed_carry v0 v1 Previous).
Qed.

Theorem next_fixed current records :
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 fixed (LoCircuit.LoCircuit.next_registers (view_state (actual choices current))).
Proof. move=>Run. exact(advance current records Run (current_fixed current records Run)). Qed.

Theorem reference_machine current records :
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 0<cycle choices current ->
 Store.acc 9626%num (lane_store (actual choices current))=[::true;true].
Proof.
 move=>Run Positive.
 have Clear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
   choices initial whole current records Startup Run Positive.
 have [_ [Mode _]]:=current_fixed current records Run
   ltac:(by rewrite (MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal (actual choices current))).
 rewrite (IMCExceptionReferenceMode.IMCExceptionReferenceMode.current_mode (actual choices current)) Mode.
 reflexivity.
Qed.

(* The comparison is sampled between delayed DUT state and the current
   reference output. The two constant values are derived at their own
   edges, without any event synchrony premise. *)
Theorem original_at_point current records :
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 forall kind,IMCExceptionCSRChecks.IMCExceptionCSRChecks.original (IMCExceptionCSRChecks.IMCExceptionCSRChecks.Status kind) choices
   (LoFormalExpr.LoFormalExpr.Cycle (cycle choices current)) (states choices current).
Proof.
 move=>Execution kind.
 have [_ [_ [_ RefNext]]]:=next_fixed current records Execution.
 destruct Execution as[reset_inputs edge_inputs st view Initialize Evaluate Prefix Trace0|before after records Past Link Eval].
 - cbn [point_of cycle actual states].
   apply (IMCExceptionCSRChecks.IMCExceptionCSRChecks.status_from_reset_words view kind).
   move=>Enabled.
   have Valid:=IMCExceptionCSRChecks.IMCExceptionCSRChecks.enabled_valid view (IMCExceptionCSRChecks.IMCExceptionCSRChecks.Status kind) Enabled.
   have Invalid:=CheckerValidInitialization.CheckerValidInitialization.first_edge_reference_valid_zero
     choices reset_inputs initial (LoFormalExpr.LoFormalExpr.Cycle 0) edge_inputs st view Initialize.
   rewrite Invalid in Valid. discriminate Valid.
 - have Previous:=current_fixed before records Past.
   destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   cbn [point_of cycle actual states] in Previous,RefNext |- *.
   apply (IMCExceptionCSRChecks.IMCExceptionCSRChecks.status_from_reset_words v1 kind).
   move=>Enabled.
   have Valid:=IMCExceptionCSRChecks.IMCExceptionCSRChecks.enabled_valid v1 (IMCExceptionCSRChecks.IMCExceptionCSRChecks.Status kind) Enabled.
   have Reset:=previous_reset_clear choices (LoFormalExpr.LoFormalExpr.Cycle k)
     (LoFormalExpr.LoFormalExpr.Cycle k.+1) older i0 s0 i1 s1 v0 v1 Valid.
   have Clear:=IMCExceptionCSRChecks.IMCExceptionCSRChecks.enabled_reference_reset_clear v1 (IMCExceptionCSRChecks.IMCExceptionCSRChecks.Status kind) Enabled.
   have [_ [_ [DStatus _]]]:=Previous Reset.
   have [_ Delay]:=MstatusRetiming.MstatusRetiming.adjacent_carry _ _ _ _ _ _ _ _ v0 v1.
   rewrite (MstatusPriorityUpdate.MstatusPriorityUpdate.actual_reference_next v1) in RefNext.
   change (MstatusPriorityUpdate.MstatusPriorityUpdate.reference_next (lane_store v1)=reset_word) in RefNext.
   rewrite /MstatusPriorityUpdate.MstatusPriorityUpdate.reference_next Clear in RefNext.
   change (Store.acc 41902%num (lane_store v1)=Store.acc 41902%num
     (LoCircuit.LoCircuit.next_registers (view_state v0))) in Delay.
   have Output:=MstatusPriorityUpdate.MstatusPriorityUpdate.actual_reference_output v1.
   change (Store.acc 9838%num (lane_store v1)=
     MstatusPriorityUpdate.MstatusPriorityUpdate.reference_data (lane_store v1)) in Output.
   rewrite Delay (MstatusRegisterStep.MstatusRegisterStep.mstatus_delay_next v0).
   unfold MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_driver_body.
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref DStatus Output RefNext. split;reflexivity.
Qed.
End Run.
Print Assumptions fixed_carry.
Print Assumptions previous_reset_clear.
Print Assumptions advance.
Print Assumptions current_fixed.
Print Assumptions next_fixed.
Print Assumptions reference_machine.
Print Assumptions original_at_point.
End IMCExceptionStatusRun.
