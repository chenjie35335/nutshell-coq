From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From firrtl Require Import LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionExecutionDomain LoRunPrefixSamples.

Module IMNoExceptionRunBoundary.
Module D := IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module Prefix := LoRunPrefixSamples.LoRunPrefixSamples.

(* Only the actual initialized execution is constrained. No result, owner,
   register equality, operand range, or event deadline is assumed. *)
Definition supported_run choices inputs : Prop := forall initial,
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::]
   (head (C.zero_sample lo_module_0_ports) (Prefix.samples inputs)) true = Some initial ->
 D.domain choices initial (Prefix.samples inputs).

Lemma actual_domain choices inputs initial :
 supported_run choices inputs ->
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::]
   (head (C.zero_sample lo_module_0_ports) (Prefix.samples inputs)) true = Some initial ->
 D.domain choices initial (Prefix.samples inputs).
Proof. move=>Support Initialize. exact (Support initial Initialize). Qed.
End IMNoExceptionRunBoundary.
