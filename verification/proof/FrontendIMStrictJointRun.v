From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendIMInstructionDomain FrontendIMOwnerExecution FrontendPCOwnerSourcePrefix ReferenceFrontendIMGuards EXFunctionExecutionPrefixes LoadSynchronizedReceiptExecution MisaIMSynchronizedRun MisaIMReferenceHistory.
Module FrontendIMStrictJointRun.













Lemma strict_prefix choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.prefix_execution choices initial whole(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current).
Proof.
 move=>Execution. destruct Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past Link Eval].
 - exact Prefix.
 - destruct Link as[k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Execution Prefix Trace1]. exact Prefix.
Qed.
Theorem valid_im_at_point choices reset_sample initial whole:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 forall current records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 (is_zero(Store.acc 8009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))) /\
 (is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))).
Proof.
 move=>Init Domain current records Execution.
 have Prefix:=strict_prefix choices initial whole current records Execution.
 destruct Prefix as[sample[samples[future[Whole Run]]]].
 have[k[tokens[stores[History Sources]]]]:=NutProof.EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.execute_nonempty choices reset_sample initial sample samples(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)Init Run.
 have WholeSources:NutProof.EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial whole stores.
 { move=>owner issue At. have Reach:=Sources owner issue At.
   rewrite Whole. exact(NutProof.FrontendPCOwnerSourcePrefix.FrontendPCOwnerSourcePrefix.reached_extend choices initial(sample::samples)future owner issue Reach). }
 have Recorded:=NutProof.FrontendIMOwnerExecution.FrontendIMOwnerExecution.recorded_from_frontend choices reset_sample initial whole k(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)tokens stores Init Domain History WholeSources.
 exact(NutProof.FrontendIMOwnerExecution.FrontendIMOwnerExecution.all_valid_im choices k(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)tokens stores History(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Recorded).
Qed.
(* The instruction domain now constructs the old MISA support INTERNALLY.
   Neither this support nor a prebuilt MISA history is an environment premise. *)
Theorem construct_misa_history choices reset_sample initial whole:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 forall current records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists seen,MisaIMReferenceHistory.MisaIMReferenceHistory.history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)seen.
Proof.
 move=>Init Domain current records Execution.
 have Support:MisaIMSynchronizedRun.MisaIMSynchronizedRun.im_run_support choices initial whole.
 { move=>point items Past.
   have[_ Checker]:=valid_im_at_point choices reset_sample initial whole Init Domain point items Past.
   exact(ReferenceFrontendIMGuards.ReferenceFrontendIMGuards.actual_im_or_idle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point)Checker). }
 exact(MisaIMSynchronizedRun.MisaIMSynchronizedRun.construct_history choices initial whole Support current records Execution).
Qed.
Print Assumptions construct_misa_history.
End FrontendIMStrictJointRun.
