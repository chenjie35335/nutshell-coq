From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require DUTPMPIMStrictRun CSRSoftwareWriteBaseZero MscratchWriteOwnerSignal MisaActualWriteBindings ReferenceFrontendIMCSRChoice FrontendIMStrictJointRun FrontendIMInstructionDomain LoadSynchronizedReceiptExecution MisaReferenceActualChoice.
Module MisaFrontendIMControls.
Module DUT:=DUTPMPIMStrictRun.DUTPMPIMStrictRun.
Module IM:=FrontendIMStrictJointRun.FrontendIMStrictJointRun.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem actual_point_controls choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 is_zero(Store.acc 43903%num(A.lane_store(P.actual choices current)))=true /\
 MisaReferenceActualChoice.MisaReferenceActualChoice.choice_10205(A.lane_store(P.actual choices current))=None.
Proof.
 move=>Init Domain current records Execution.
 have Nonwrite:=DUT.actual_nonwrite choices reset_sample initial whole Init Domain current records Execution.
 have Base:=CSRSoftwareWriteBaseZero.CSRSoftwareWriteBaseZero.actual_nonwrite_path(P.actual choices current)Nonwrite.
 have Clear:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left(P.actual choices current)43903%num 43804%num 43908%num
  ltac:(apply MisaActualWriteBindings.MisaActualWriteBindings.pending;cbn[MisaActualWriteBindings.MisaActualWriteBindings.statements List.In];tauto)Base.
 have[_ RawIM]:=IM.valid_im_at_point choices reset_sample initial whole Init Domain current records Execution.
 have Choice:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.actual_no_choice(P.actual choices current)RawIM.
 exact(conj Clear Choice).
Qed.
End MisaFrontendIMControls.
Print Assumptions MisaFrontendIMControls.actual_point_controls.
