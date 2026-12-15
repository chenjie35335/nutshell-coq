From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendIMCLegalInstructionDomain FrontendIMCLegalOwnerExecution FrontendPCOwnerSourcePrefix EXFunctionExecutionPrefixes LoadSynchronizedReceiptExecution.
Module FrontendIMCLegalStrictJointRun.
Lemma strict_prefix choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.prefix_execution choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current).
Proof.
 move=>Execution. destruct Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past Link Eval].
 - exact Prefix.
 - destruct Link as[k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Execution Prefix Trace1]. exact Prefix.
Qed.
Theorem valid_imc_at_point choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 (is_zero(Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))) /\
 (is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))).
Proof.
 move=>Init Domain current records Execution.
 have Prefix:=strict_prefix choices initial whole current records Execution.
 destruct Prefix as[sample[samples[future[Whole Run]]]].
 have[k[tokens[stores[History Sources]]]]:=EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.execute_nonempty choices reset_sample initial sample samples(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)Init Run.
 have WholeSources:EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial whole stores.
 { move=>owner issue At. have Reach:=Sources owner issue At.
   rewrite Whole. exact(FrontendPCOwnerSourcePrefix.FrontendPCOwnerSourcePrefix.reached_extend choices initial(sample::samples)future owner issue Reach). }
 have Recorded:=FrontendIMCLegalOwnerExecution.FrontendIMCLegalOwnerExecution.recorded_from_frontend choices reset_sample initial whole k(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)tokens stores Init Domain History WholeSources.
 exact(FrontendIMCLegalOwnerExecution.FrontendIMCLegalOwnerExecution.all_valid_imc choices k(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)tokens stores History(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Recorded).
Qed.
Print Assumptions valid_imc_at_point.
End FrontendIMCLegalStrictJointRun.
