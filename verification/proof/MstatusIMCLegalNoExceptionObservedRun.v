From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require MstatusIMCLegalNoExceptionLiveRun MstatusIMCLegalNoExceptionDUTControls MstatusIMCLegalNoExceptionClockAgreement MstatusCSRAssertionObservation MstatusReferenceIMCLegalNormalHold MstatusPriorityUpdate MstatusRetiming MstatusRegisterStep MstatusRegisterBindings MstatusOldStateHistory FrontendIMCLegalStrictJointRun IMCLegalNoExceptionActualPoint IMCLegalNoExceptionExecutionDomain LoadSynchronizedReceiptExecution CheckerValidInitialization PipelineResetCoherence MscratchPhaseControl GeneralCommitObservation ParameterizedRFTransitionCone.
Module MstatusIMCLegalNoExceptionObservedRun.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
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
Theorem original_at_point choices inputs initial current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 forall kind,MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.original kind choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current).
Proof.
 move=>Init Domain Execution kind.
 have Live:=MstatusIMCLegalNoExceptionLiveRun.MstatusIMCLegalNoExceptionLiveRun.actual_live_equal choices inputs initial Init Domain current records Execution.
 have[_ RawIM]:=FrontendIMCLegalStrictJointRun.FrontendIMCLegalStrictJointRun.valid_imc_at_point choices _ initial _ Init(IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.imc_domain choices initial _ Domain)current records Execution.
 have NoExc:=IMCLegalNoExceptionActualPoint.IMCLegalNoExceptionActualPoint.reference_clear choices initial _ current records Domain Execution.
 destruct Execution as[reset_inputs edge_inputs states view Initialize Evaluate Prefix Trace0|before after records Past Link Eval].
 - cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]. apply(MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.original_from_enabled_equal view kind). move=>Enabled.
   have Valid:=MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.enabled_valid view kind Enabled.
   have Invalid:=CheckerValidInitialization.CheckerValidInitialization.first_edge_reference_valid_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)edge_inputs states view Initialize.
   rewrite Invalid in Valid. discriminate Valid.
 - have Quiet:=MstatusIMCLegalNoExceptionDUTControls.MstatusIMCLegalNoExceptionDUTControls.actual_quiet choices inputs initial before records Init Domain Past.
   destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in Live,RawIM,NoExc,Quiet|-*.
   apply(MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.original_from_enabled_equal v1 kind). move=>Enabled.
   have Valid:=MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.enabled_valid v1 kind Enabled.
   have Reset:=previous_reset_clear choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 Valid.
   have RefReset:=MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.enabled_reference_reset_clear v1 kind Enabled.
   have[Trap[MRet[SRet[URet[MWrite SWrite]]]]]:=Quiet Reset.
   have[DUTCarry DelayCarry]:=MstatusRetiming.MstatusRetiming.adjacent_carry choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1.
   have Current:Store.acc 41901%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41901%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)).
   { rewrite DUTCarry(MstatusPriorityUpdate.MstatusPriorityUpdate.actual_dut_next v0)/MstatusPriorityUpdate.MstatusPriorityUpdate.dut_next Reset.
     exact(MstatusIMCLegalNoExceptionClockAgreement.MstatusIMCLegalNoExceptionClockAgreement.dut_data_hold v0 Trap MRet SRet URet MWrite SWrite). }
   have Delay:Store.acc 41902%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41901%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)).
   { rewrite DelayCarry(MstatusRegisterStep.MstatusRegisterStep.mstatus_delay_next v0).
     cbn[MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_driver_body]. by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref. }
   have RefOutput:Store.acc 9838%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 9687%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)).
   { rewrite(MstatusPriorityUpdate.MstatusPriorityUpdate.actual_reference_output v1)(MstatusReferenceIMCLegalNormalHold.MstatusReferenceIMCLegalNormalHold.reference_data_hold v1 RawIM NoExc RefReset).
     by rewrite(MstatusOldStateHistory.MstatusOldStateHistory.actual_reference_old_field v1)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. }
   by rewrite Delay RefOutput -Live Current !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End MstatusIMCLegalNoExceptionObservedRun.
