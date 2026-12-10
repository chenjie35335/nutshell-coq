From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceIMLoadNoExceptionReadValid MemoryReadEnableFromActualValid IMNoExceptionActualPoint ActualReferenceReset EXMemoryNoExceptionFinalOldHead LoadSynchronizedReceiptExecution.
Module IMSelectedLoadActualOldHead.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Load:=ReferenceIMLoadSelection.ReferenceIMLoadSelection.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module Prop:=LoFormalVerification.LoFormalVerification.
Lemma actual_point choices(current:P.point choices):
 P.point_of(P.actual choices current)(P.tokens choices current)(P.stores choices current)(P.entry choices current)(P.labels choices current)(P.cache choices current)(P.query choices current)(P.output choices current)=current.
Proof. destruct current;reflexivity. Qed.
Theorem read_enabled choices inputs initial current records n:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->n<7 ->
 is_zero(Store.acc(Load.guard n)(A.lane_store(P.actual choices current)))=false ->is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))=true ->
 Prop.expr_true choices(F.Cycle(P.cycle choices current))[::](F.PropertyEnable 81)lo_module_0_ports lo_module_0_stmts lo_assert_81_enable(V.view_state(P.actual choices current)).
Proof.
 move=>Init Domain Execution Bound Selected Reset.
 have Clear:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.reference_clear choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records Domain Execution.
 have RefReset:is_zero(Store.acc 8902%num(A.lane_store(P.actual choices current)))=true by rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal(P.actual choices current)).
 have Valid:=ReferenceIMLoadNoExceptionReadValid.ReferenceIMLoadNoExceptionReadValid.selected_read_valid(P.actual choices current)n Bound Selected Clear RefReset.
 exact(MemoryReadEnableFromActualValid.MemoryReadEnableFromActualValid.enabled(P.actual choices current)Valid Reset).
Qed.
Theorem actual_old_head choices inputs initial current records n:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->n<7 ->
 is_zero(Store.acc(Load.guard n)(A.lane_store(P.actual choices current)))=false ->is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))=true ->
 exists owner issue captured old,
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)old current /\
 P.labels choices old=[::Some captured] /\J.capture_token captured=Some owner /\T.checker_token(P.tokens choices current)=Some owner /\P.stores choices current owner=Some issue.
Proof.
 move=>Init Along Domain Execution Bound Selected Reset.
 have Enabled:=read_enabled choices inputs initial current records n Init Domain Execution Bound Selected Reset.
 have Actual:=S.actual_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records Execution.
 have Result:=EXMemoryNoExceptionFinalOldHead.EXMemoryNoExceptionFinalOldHead.read_enabled_old_head(P.cycle choices current)(P.actual choices current)inputs initial(P.tokens choices current)(P.stores choices current)(P.entry choices current)(P.labels choices current)(P.cache choices current)(P.query choices current)(P.output choices current)Init Along Domain Actual Enabled.
 rewrite actual_point in Result. exact Result.
Qed.
Print Assumptions actual_old_head.
End IMSelectedLoadActualOldHead.
