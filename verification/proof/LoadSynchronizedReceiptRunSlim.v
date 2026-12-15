From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadSynchronizedReceiptRun.
Module LoadSynchronizedReceiptRunSlim.






(* The endpoint uses only these three fields. The stronger raw API still
   retains data-history/erase/birth certificates for other clients. *)
Theorem execute_prefix choices inputs initial sample samples future final:
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some final ->
 exists current records,
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current=final /\NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current=size samples.
Proof.
 move=>Whole Initialize Run.
 pose proof(NutProof.LoadSynchronizedReceiptRun.LoadSynchronizedReceiptRun.execute_prefix choices inputs initial sample samples future final Whole Initialize Run)as FullResult.
 destruct FullResult as[current[records[Execution[State[Cycle Rest]]]]].
 exists current,records. exact(conj Execution(conj State Cycle)).
Qed.
Print Assumptions execute_prefix.
End LoadSynchronizedReceiptRunSlim.
