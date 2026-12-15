From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMWeakPCFrontier LoadSynchronizedReceiptExecution LoRunPrefixSamples.
Module IMCMemoryBankExecution.
(* This provider is an internal result of the joint RF/PC induction.
   Final supported_run predicates must discharge it, never assume it. *)
Definition guarded_bank {choices}(point:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point)))=true ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point)).
Definition bank_execution choices inputs initial:Prop:=forall current records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->guarded_bank current.
Lemma from_joint choices inputs initial:
 (forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 IMWeakPCFrontier.IMWeakPCFrontier.weak_joint(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)) ->
 bank_execution choices inputs initial.
Proof. move=>Joint current records Execution. exact(proj1(Joint current records Execution)). Qed.
End IMCMemoryBankExecution.
