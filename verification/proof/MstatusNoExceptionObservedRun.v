From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require MstatusNoExceptionLiveRun MstatusNoExceptionDUTControls MstatusNoExceptionClockAgreement MstatusCSRAssertionObservation MstatusReferenceIMNormalHold MstatusPriorityUpdate MstatusRetiming MstatusRegisterStep MstatusRegisterBindings MstatusOldStateHistory FrontendIMStrictJointRun IMNoExceptionActualPoint IMNoExceptionExecutionDomain LoadSynchronizedReceiptExecution CheckerValidInitialization PipelineResetCoherence MscratchPhaseControl GeneralCommitObservation ParameterizedRFTransitionCone.
Module MstatusNoExceptionObservedRun.
Module O:=MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module RF:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module U:=MstatusPriorityUpdate.MstatusPriorityUpdate.
Local Opaque lo_module_0_stmts C.pending C.type_env TE.vtyp R.eval_module.
Lemma previous_reset_clear choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(current:V.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 9772%num(A.lane_store current))=false ->is_zero(Store.acc 41544%num(A.lane_store before))=true.
Proof.
 move=>Valid. case Reset:(is_zero(Store.acc 41544%num(A.lane_store before)));first reflexivity.
 have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices p0 older i0 s0 before.
 have ResetChecker:is_zero(Store.acc 7922%num(A.lane_store before))=false.
 { rewrite CheckerReset -(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal before). exact Reset. }
 have Bubble:=GeneralCommitObservation.reference_valid_two_views_reset choices p0 p1 older i0 s0 i1 s1 before current ResetChecker.
 rewrite Bubble in Valid. discriminate Valid.
Qed.
Theorem original_at_point choices inputs initial current records:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 forall kind,O.original kind choices(F.Cycle(P.cycle choices current))(P.states choices current).
Proof.
 move=>Init Domain Execution kind.
 have Live:=MstatusNoExceptionLiveRun.MstatusNoExceptionLiveRun.actual_live_equal choices inputs initial Init Domain current records Execution.
 have[_ RawIM]:=FrontendIMStrictJointRun.FrontendIMStrictJointRun.valid_im_at_point choices _ initial _ Init(D.im_domain choices initial _ Domain)current records Execution.
 have NoExc:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.reference_clear choices initial _ current records Domain Execution.
 destruct Execution as[reset_inputs edge_inputs states view Initialize Evaluate Prefix Trace0|before after records Past Link Eval].
 - cbn[P.point_of P.cycle P.states P.actual]. apply(O.original_from_enabled_equal view kind). move=>Enabled.
   have Valid:=O.enabled_valid view kind Enabled.
   have Invalid:=CheckerValidInitialization.CheckerValidInitialization.first_edge_reference_valid_zero choices reset_inputs initial(F.Cycle 0)edge_inputs states view Initialize.
   rewrite Invalid in Valid. discriminate Valid.
 - have Quiet:=MstatusNoExceptionDUTControls.MstatusNoExceptionDUTControls.actual_quiet choices inputs initial before records Init Domain Past.
   destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   cbn[P.point_of P.cycle P.states P.actual]in Live,RawIM,NoExc,Quiet|-*.
   apply(O.original_from_enabled_equal v1 kind). move=>Enabled.
   have Valid:=O.enabled_valid v1 kind Enabled.
   have Reset:=previous_reset_clear choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1 Valid.
   have RefReset:=O.enabled_reference_reset_clear v1 kind Enabled.
   have[Trap[MRet[SRet[URet[MWrite SWrite]]]]]:=Quiet Reset.
   have[DUTCarry DelayCarry]:=MstatusRetiming.MstatusRetiming.adjacent_carry choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1.
   have Current:Store.acc 41901%num(A.lane_store v1)=C.fit(Fuint 64)(Store.acc 41901%num(A.lane_store v0)).
   { rewrite DUTCarry(U.actual_dut_next v0)/U.dut_next Reset.
     exact(MstatusNoExceptionClockAgreement.MstatusNoExceptionClockAgreement.dut_data_hold v0 Trap MRet SRet URet MWrite SWrite). }
   have Delay:Store.acc 41902%num(A.lane_store v1)=C.fit(Fuint 64)(Store.acc 41901%num(A.lane_store v0)).
   { rewrite DelayCarry(MstatusRegisterStep.MstatusRegisterStep.mstatus_delay_next v0).
     cbn[MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_driver_body]. by rewrite RF.value_ref. }
   have RefOutput:Store.acc 9838%num(A.lane_store v1)=C.fit(Fuint 64)(Store.acc 9687%num(A.lane_store v1)).
   { rewrite(U.actual_reference_output v1)(MstatusReferenceIMNormalHold.MstatusReferenceIMNormalHold.reference_data_hold v1 RawIM NoExc RefReset).
     by rewrite(MstatusOldStateHistory.MstatusOldStateHistory.actual_reference_old_field v1)RF.fit_idempotent. }
   by rewrite Delay RefOutput -Live Current !RF.fit_idempotent.
Qed.
End MstatusNoExceptionObservedRun.
Print Assumptions MstatusNoExceptionObservedRun.original_at_point.
