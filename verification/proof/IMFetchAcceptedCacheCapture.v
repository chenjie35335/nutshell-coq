From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FetchDirectAcceptedCacheCapture IMFetchRequestDirect IMFetchAcceptedQueueHistory.
Module IMFetchAcceptedCacheCapture.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module H:=IMFetchAcceptedQueueHistory.IMFetchAcceptedQueueHistory.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Theorem actual_capture_iff choices reset_inputs initial whole current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole current records ->
 (is_zero(Store.acc 5630%num(A.lane_store(P.actual choices current))))=false <->
 H.accepted(A.lane_store(P.actual choices current)).
Proof.
 move=>Init Domain Execution. split.
 - exact(IMFetchRequestDirect.IMFetchRequestDirect.actual_cache_capture_accepted choices reset_inputs initial whole Init Domain current records Execution).
 - move=>[Valid Ready].
   have Direct:=IMFetchRequestDirect.IMFetchRequestDirect.actual_direct choices reset_inputs initial whole Init Domain current records Execution.
   by rewrite(FetchDirectAcceptedCacheCapture.FetchDirectAcceptedCacheCapture.actual_direct_accepted(P.actual choices current)Direct Valid Ready).
Qed.
Theorem actual_accepted_tag choices reset_inputs initial whole current records cache relay:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole current records ->
 H.accepted(A.lane_store(P.actual choices current)) ->
 T.next_cache(P.cycle choices current)(A.lane_store(P.actual choices current))cache relay=Some(P.cycle choices current,A.lane_store(P.actual choices current)).
Proof.
 move=>Init Domain Execution Accepted.
 have Active:=proj2(actual_capture_iff choices reset_inputs initial whole current records Init Domain Execution)Accepted.
 have Direct:=IMFetchRequestDirect.IMFetchRequestDirect.actual_direct choices reset_inputs initial whole Init Domain current records Execution.
 by rewrite /T.next_cache Active /T.selected Direct.
Qed.
Theorem actual_unaccepted_hold choices reset_inputs initial whole current records cache relay:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole current records ->
 ~H.accepted(A.lane_store(P.actual choices current)) ->
 T.next_cache(P.cycle choices current)(A.lane_store(P.actual choices current))cache relay=cache.
Proof.
 move=>Init Domain Execution Unaccepted.
 have Clear:is_zero(Store.acc 5630%num(A.lane_store(P.actual choices current)))=true.
 { case Active:(is_zero(Store.acc 5630%num(A.lane_store(P.actual choices current))));first reflexivity.
   exfalso. apply Unaccepted. exact(proj1(actual_capture_iff choices reset_inputs initial whole current records Init Domain Execution)Active). }
 by rewrite /T.next_cache Clear.
Qed.
Print Assumptions actual_capture_iff.
End IMFetchAcceptedCacheCapture.
