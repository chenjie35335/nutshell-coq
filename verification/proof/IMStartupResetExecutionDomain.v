From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IMNoExceptionActualPoint FetchResetAliases.
Module IMStartupResetExecutionDomain.
Module E:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module X:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
(* User-authorized startup protocol: the actual top reset INPUT is high at
   execution Cycle 0 and low at every later execution cycle. E.reached records
   execute_samples edges, not the separate formal Initial evaluation. *)
Definition domain choices initial whole:Prop:=forall cycle store,
 E.reached choices initial whole cycle store ->Store.acc 2%num store=[::cycle==0].
Theorem reached_input choices initial whole cycle store:
 domain choices initial whole ->E.reached choices initial whole cycle store ->Store.acc 2%num store=[::cycle==0].
Proof. move=>Domain Reached. exact(Domain cycle store Reached). Qed.
Theorem actual_core_word choices initial whole current records:
 domain choices initial whole ->S.execution choices initial whole current records ->
 Store.acc 1297%num(A.lane_store(P.actual choices current))=[::P.cycle choices current==0].
Proof.
 move=>Domain Past.
 have Reached:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial whole current records Past.
 rewrite(FetchResetAliases.FetchResetAliases.core_source(P.actual choices current))(Domain _ _ Reached).
 by case:(P.cycle choices current==0).
Qed.
Theorem actual_cycle0_hot choices initial whole current records:
 domain choices initial whole ->S.execution choices initial whole current records ->P.cycle choices current=0 ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))=false.
Proof. move=>Domain Past Cycle. by rewrite(actual_core_word _ _ _ _ _ Domain Past)Cycle. Qed.
Theorem actual_later_clear choices initial whole current records:
 domain choices initial whole ->S.execution choices initial whole current records ->0<P.cycle choices current ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))=true.
Proof.
 move=>Domain Past Positive. rewrite(actual_core_word _ _ _ _ _ Domain Past).
 destruct(P.cycle choices current);[discriminate Positive|reflexivity].
Qed.
End IMStartupResetExecutionDomain.
