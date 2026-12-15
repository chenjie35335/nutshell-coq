From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceIMActualSelection FrontendIMCStrictJointRun FrontendIMCLegalInstructionDomain IMCNoExceptionExecutionDomain.
Module ReferenceIMCOrdinaryActualSelection.






Theorem same_run_selected choices reset_sample initial whole current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial whole ->NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 low 2(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=ones 2 ->
 exists row,List.In row NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows /\is_zero(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id row)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false.
Proof.
 move=>Init Domain Past Valid Encoding.
 have[_ Reference]:=FrontendIMCStrictJointRun.FrontendIMCStrictJointRun.valid_imc_at_point choices reset_sample initial whole Init(NutProof.IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.imc_domain choices initial whole Domain)current records Past.
 have Word:=Reference Valid. destruct Word as[Ordinary|Compressed].
 - exact(ReferenceIMActualSelection.ReferenceIMActualSelection.actual_selected(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Ordinary Valid).
 - have Low:=FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word_low_two _ Compressed.
   rewrite Encoding eqxx in Low. discriminate Low.
Qed.
Print Assumptions same_run_selected.
End ReferenceIMCOrdinaryActualSelection.
