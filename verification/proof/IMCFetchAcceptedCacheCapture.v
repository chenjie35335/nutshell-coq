From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FetchDirectAcceptedCacheCapture IMCFetchRequestDirect IMCFetchAcceptedQueueHistory.
Module IMCFetchAcceptedCacheCapture.
Theorem actual_capture_iff choices reset_inputs initial whole current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 (is_zero(Store.acc 5630%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))))=false <->
 IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Proof.
 move=>Init Domain Execution. split.
 - exact(IMCFetchRequestDirect.IMCFetchRequestDirect.actual_cache_capture_accepted choices reset_inputs initial whole Init Domain current records Execution).
 - move=>[Valid Ready].
   have Direct:=IMCFetchRequestDirect.IMCFetchRequestDirect.actual_direct choices reset_inputs initial whole Init Domain current records Execution.
   by rewrite(FetchDirectAcceptedCacheCapture.FetchDirectAcceptedCacheCapture.actual_direct_accepted(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Direct Valid Ready).
Qed.
Theorem actual_accepted_tag choices reset_inputs initial whole current records cache relay:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)) ->
 FetchRequestTagHistory.FetchRequestTagHistory.next_cache(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))cache relay=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current,ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Proof.
 move=>Init Domain Execution Accepted.
 have Active:=proj2(actual_capture_iff choices reset_inputs initial whole current records Init Domain Execution)Accepted.
 have Direct:=IMCFetchRequestDirect.IMCFetchRequestDirect.actual_direct choices reset_inputs initial whole Init Domain current records Execution.
 by rewrite /FetchRequestTagHistory.FetchRequestTagHistory.next_cache Active /FetchRequestTagHistory.FetchRequestTagHistory.selected Direct.
Qed.
Theorem actual_unaccepted_hold choices reset_inputs initial whole current records cache relay:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 ~IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)) ->
 FetchRequestTagHistory.FetchRequestTagHistory.next_cache(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))cache relay=cache.
Proof.
 move=>Init Domain Execution Unaccepted.
 have Clear:is_zero(Store.acc 5630%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true.
 { case Active:(is_zero(Store.acc 5630%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))));first reflexivity.
   exfalso. apply Unaccepted. exact(proj1(actual_capture_iff choices reset_inputs initial whole current records Init Domain Execution)Active). }
 by rewrite /FetchRequestTagHistory.FetchRequestTagHistory.next_cache Clear.
Qed.
End IMCFetchAcceptedCacheCapture.
