From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendIMInstructionDomain FrontendIMOwnerExecution FrontendPCOwnerSourcePrefix ReferenceFrontendIMGuards EXFunctionExecutionPrefixes LoadSynchronizedReceiptExecution MisaIMSynchronizedRun MisaIMReferenceHistory.
Module FrontendIMStrictJointRun.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module O:=FrontendIMOwnerExecution.FrontendIMOwnerExecution.
Module X:=EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.
Module E:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module Q:=FrontendPCOwnerSourcePrefix.FrontendPCOwnerSourcePrefix.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Lemma strict_prefix choices initial whole current records:
 S.execution choices initial whole current records ->EF.prefix_execution choices initial whole(P.states choices current).
Proof.
 move=>Execution. destruct Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past Link Eval].
 - exact Prefix.
 - destruct Link as[k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Execution Prefix Trace1]. exact Prefix.
Qed.
Theorem valid_im_at_point choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 (is_zero(Store.acc 8009%num(A.lane_store(P.actual choices current)))=false ->D.im_word(Store.acc 7678%num(A.lane_store(P.actual choices current)))) /\
 (is_zero(Store.acc 9772%num(A.lane_store(P.actual choices current)))=false ->D.im_word(Store.acc 9773%num(A.lane_store(P.actual choices current)))).
Proof.
 move=>Init Domain current records Execution.
 have Prefix:=strict_prefix choices initial whole current records Execution.
 destruct Prefix as[sample[samples[future[Whole Run]]]].
 have[k[tokens[stores[History Sources]]]]:=X.execute_nonempty choices reset_sample initial sample samples(P.states choices current)Init Run.
 have WholeSources:X.sources_reached choices initial whole stores.
 { move=>owner issue At. have Reach:=Sources owner issue At.
   rewrite Whole. exact(Q.reached_extend choices initial(sample::samples)future owner issue Reach). }
 have Recorded:=O.recorded_from_frontend choices reset_sample initial whole k(P.states choices current)tokens stores Init Domain History WholeSources.
 exact(O.all_valid_im choices k(P.states choices current)tokens stores History(P.actual choices current)Recorded).
Qed.
(* The instruction domain now constructs the old MISA support INTERNALLY.
   Neither this support nor a prebuilt MISA history is an environment premise. *)
Theorem construct_misa_history choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 exists seen,MisaIMReferenceHistory.MisaIMReferenceHistory.history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)seen.
Proof.
 move=>Init Domain current records Execution.
 have Support:MisaIMSynchronizedRun.MisaIMSynchronizedRun.im_run_support choices initial whole.
 { move=>point items Past.
   have[_ Checker]:=valid_im_at_point choices reset_sample initial whole Init Domain point items Past.
   exact(ReferenceFrontendIMGuards.ReferenceFrontendIMGuards.actual_im_or_idle(P.actual choices point)Checker). }
 exact(MisaIMSynchronizedRun.MisaIMSynchronizedRun.construct_history choices initial whole Support current records Execution).
Qed.
Print Assumptions construct_misa_history.
End FrontendIMStrictJointRun.
