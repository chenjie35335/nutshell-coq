From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutProof Require Import NutCoreModel LoRunObservation DUTAdd64OutputContract.
Theorem add64_output_successful_run choices inputs result :
 generated_lo_run choices inputs = Some result ->
 add64_output_observation (ARC.final_state result).
Proof.
 move=> Run. eapply (successful_run_observation choices (0%num) [::lo_module_0] inputs result
 (fun _ states => add64_output_observation states)); [|exact Run].
 move=> phase previous sample resetting states Evaluation.
 exact (add64_output_successful_evaluation choices phase previous sample resetting states Evaluation).
Qed.
Print Assumptions add64_output_successful_run.
