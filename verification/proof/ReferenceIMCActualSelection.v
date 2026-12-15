From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FrontendIMCInstructionDomain ReferenceIMCSRGuardExclusion ReferenceFrontendIMCCSRChoice ReferenceBitwiseGuardExclusion DecoderMaskSemantics DecoderMaskProjection ParameterizedRFTransitionCone ReferenceFrontendIMCActualSelection FrontendIMCStrictJointRun IMCNoExceptionExecutionDomain LoadSynchronizedReceiptExecution IMCLegalReferenceActualSelection.
Module ReferenceIMCActualSelection.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_selected:
 FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 (exists row,List.In row ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows /\is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id row)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false) \/
 (exists f,List.In f FrontendIMCFamilyCoverage.FrontendIMCFamilyCoverage.families /\is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id(ReferenceFrontendIMCActualSelection.ReferenceFrontendIMCActualSelection.reference_row f))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false).
Proof.
 move=>IM Valid.
 exact(ReferenceFrontendIMCActualSelection.ReferenceFrontendIMCActualSelection.decoded_selected view
 (ReferenceFrontendIMCCSRChoice.ReferenceFrontendIMCCSRChoice.decoded_imc view IM Valid)).
Qed.
End Actual.
Theorem same_run_selected choices reset_sample initial whole current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 (exists row,List.In row ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows /\is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id row)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false) \/
 (exists f,List.In f FrontendIMCFamilyCoverage.FrontendIMCFamilyCoverage.families /\is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id(ReferenceFrontendIMCActualSelection.ReferenceFrontendIMCActualSelection.reference_row f))(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false).
Proof.
 move=>Init Domain Execution Reset Valid.
 exact(IMCLegalReferenceActualSelection.IMCLegalReferenceActualSelection.at_point choices reset_sample initial whole Init Domain current records Execution Reset Valid).
Qed.
End ReferenceIMCActualSelection.
