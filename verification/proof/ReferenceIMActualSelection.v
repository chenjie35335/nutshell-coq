From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FrontendIMInstructionDomain ReferenceIMCSRGuardExclusion ReferenceFrontendIMCSRChoice ReferenceBitwiseGuardExclusion DecoderMaskSemantics DecoderMaskProjection ParameterizedRFTransitionCone ReferenceFrontendIMGuards FrontendIMStrictJointRun IMNoExceptionExecutionDomain LoadSynchronizedReceiptExecution.
Module ReferenceIMActualSelection.







Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_selected:
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists row,List.In row NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows /\is_zero(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id row)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>IM Valid.
 exact(ReferenceFrontendIMGuards.ReferenceFrontendIMGuards.decoded_selected view
 (ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view IM Valid)).
Qed.
End Actual.



Theorem same_run_selected choices reset_sample initial whole current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial whole ->NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 exists row,List.In row NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows /\is_zero(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id row)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false.
Proof.
 move=>Init Domain Execution Valid.
 have[_ ReferenceIM]:=FrontendIMStrictJointRun.FrontendIMStrictJointRun.valid_im_at_point choices reset_sample initial whole Init(NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.im_domain choices initial whole Domain)current records Execution.
 exact(actual_selected(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)(ReferenceIM Valid)Valid).
Qed.
Print Assumptions same_run_selected.
End ReferenceIMActualSelection.
