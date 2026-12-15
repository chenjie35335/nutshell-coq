From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From firrtl Require Import LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionExecutionDomain LoRunPrefixSamples.

Module IMNoExceptionRunBoundary.






(* Only the actual initialized execution is constrained. No result, owner,
   register equality, operand range, or event deadline is assumed. *)
Definition supported_run choices inputs : Prop := forall initial,
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::]
   (head (firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports) (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true = Some initial ->
 NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).

Lemma actual_domain choices inputs initial :
 supported_run choices inputs ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::]
   (head (firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports) (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true = Some initial ->
 NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Proof. move=>Support Initialize. exact (Support initial Initialize). Qed.
End IMNoExceptionRunBoundary.
