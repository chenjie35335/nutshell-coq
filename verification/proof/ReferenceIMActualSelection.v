From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FrontendIMInstructionDomain ReferenceIMCSRGuardExclusion ReferenceFrontendIMCSRChoice ReferenceBitwiseGuardExclusion DecoderMaskSemantics DecoderMaskProjection ParameterizedRFTransitionCone ReferenceFrontendIMGuards FrontendIMStrictJointRun IMNoExceptionExecutionDomain LoadSynchronizedReceiptExecution.
Module ReferenceIMActualSelection.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module G:=ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module M:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem actual_selected:
 D.im_word(Store.acc 9773%num(A.lane_store view)) ->is_zero(Store.acc 9772%num(A.lane_store view))=false ->
 exists row,List.In row G.im_rows /\is_zero(Store.acc(B.class_id row)(A.lane_store view))=false.
Proof.
 move=>IM Valid.
 exact(ReferenceFrontendIMGuards.ReferenceFrontendIMGuards.decoded_selected view
 (ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view IM Valid)).
Qed.
End Actual.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module E:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module Scope:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Theorem same_run_selected choices reset_sample initial whole current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 Scope.domain choices initial whole ->S.execution choices initial whole current records ->
 is_zero(Store.acc 9772%num(A.lane_store(E.actual choices current)))=false ->
 exists row,List.In row G.im_rows /\is_zero(Store.acc(B.class_id row)(A.lane_store(E.actual choices current)))=false.
Proof.
 move=>Init Domain Execution Valid.
 have[_ ReferenceIM]:=FrontendIMStrictJointRun.FrontendIMStrictJointRun.valid_im_at_point choices reset_sample initial whole Init(Scope.im_domain choices initial whole Domain)current records Execution.
 exact(actual_selected(E.actual choices current)(ReferenceIM Valid)Valid).
Qed.
Print Assumptions same_run_selected.
End ReferenceIMActualSelection.
