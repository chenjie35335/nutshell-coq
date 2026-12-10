From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTQueuePacketOriginHistory.
Module DUTQueueOriginExecution.
Theorem history_execution choices k states origins :
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states origins ->
 exists initial_inputs initial first sample samples,
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] (0%num) [::] [::] initial_inputs true = Some initial /\
 first + size samples = k /\
 LoFormalCircuit.LoFormalCircuit.execute_samples choices first [::NutCoreModel.lo_module_0] (0%num) (sample::samples) initial = Some states.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 origins v0 v1 History IH Evaluate].
 - exists initial_inputs,initial,k,inputs,[::]. split; first exact Initialize.
   split; first by rewrite addn0.
   cbn [LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity.
 - destruct IH as [initial_inputs [initial [first [sample [samples [Initialize [Time Run]]]]]]].
   exists initial_inputs,initial,first,sample,(samples++[::i1]). split; first exact Initialize.
   split.
   + rewrite size_cat /= addn1 addnS Time. reflexivity.
   + change (LoFormalCircuit.LoFormalCircuit.execute_samples choices first [::NutCoreModel.lo_module_0] (0%num) ((sample::samples)++[::i1]) initial = Some s1).
     rewrite LoFormalCircuit.LoFormalCircuit.execute_samples_append Run.
     cbn [size]. rewrite addnS Time.
     cbn [LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity.
Qed.
Print Assumptions history_execution.
End DUTQueueOriginExecution.
