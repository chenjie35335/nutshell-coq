From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require NutCoreExecutionWitness NutCoreSegmentSetup CSRReplaySequenceSuccess CSRReplayActualCycleHandler RunComposition LoRunPrefixSamples.
Module IMIdleOneSampleExecution.




Definition inputs:seq(VarOrder.T*seq bits):=map(fun field=>(field.1,[::field.2]))(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports).
Definition choices:=NutCoreExecutionWitness.nut_witness_choices.
Lemma input_count:firrtl.LoFormalCircuit.LoFormalCircuit.input_count inputs= 1.
Proof. vm_compute;reflexivity. Qed.
Lemma shape:RunComposition.RunComposition.input_shape lo_module_0_ports[::lo_module_0]inputs=true.
Proof. vm_compute;reflexivity. Qed.
Lemma samples:RunComposition.RunComposition.samples_of inputs=[::firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports].
Proof. vm_compute;reflexivity. Qed.
Lemma prefix_samples:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=[::firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports].
Proof. exact samples. Qed.
Lemma valid:firrtl.LoCircuit.LoCircuit.valid_sample lo_module_0_ports(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)=true.
Proof. exact NutCoreExecutionWitness.nut_empty_initial_sample_valid. Qed.
Lemma sample_good:NutProof.CSRReplaySequenceSuccess.CSRReplaySequenceSuccess.sample_ok(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma initial_sample:NutCoreSegmentSetup.nut_seg_inputs=firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports.
Proof. reflexivity. Qed.
Local Opaque firrtl.LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem actual_run_success:
 exists initial final result,
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)true=Some initial /\
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle 0)1[::lo_module_0]0%num[::]initial(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)false=Some final /\
 generated_lo_run choices inputs=Some result /\firrtl.LoCircuit.LoCircuit.final_state result=final.
Proof.
 have[initial[Initialize Typed]]:=NutProof.CSRReplaySequenceSuccess.CSRReplaySequenceSuccess.actual_initial_success_typed.
 have Handler:=CSRReplayActualCycleHandler.CSRReplayActualCycleHandler.actual_cycle_handler choices NutCoreExecutionWitness.nut_witness_choices_well_formed.
 have[final[Evaluate Final]]:=Handler(firrtl.LoFormalExpr.LoFormalExpr.Cycle 0)initial(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)Typed sample_good.
 have Init:firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)true=Some initial.
 { rewrite initial_sample in Initialize. fold choices in Initialize. exact Initialize. }
 have Execute:firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num[::firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports]initial=Some final.
 { cbn[firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity. }
 exists initial,final,(firrtl.LoCircuit.LoCircuit.Execution final(firrtl.LoFormalCircuit.LoFormalCircuit.input_count inputs)). split;first exact Init. split;first exact Evaluate. split;last reflexivity.
 unfold generated_lo_run,generated_lo_circuit.
 apply(RunComposition.RunComposition.run_from_zero_first_sample choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs initial final).
 - exact x0_top_lookup.
 - exact shape.
 - rewrite samples. vm_compute;reflexivity.
 - by rewrite samples.
 - exact Init.
 - by rewrite samples.
Qed.
End IMIdleOneSampleExecution.
Print Assumptions IMIdleOneSampleExecution.actual_run_success.
