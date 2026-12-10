From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances.
From NutProof Require LoRunPrefixSamples OriginalMemoryWidthConditionalRun MemoryWidthInitialInactive.
Module OriginalMemoryWidthConditional.
Definition supported_run:=OriginalMemoryWidthConditionalRun.OriginalMemoryWidthConditionalRun.supported_run.
Theorem initial_assert78 choices inputs states:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 lo_assert_backend_wbu_checker_assert_19_78 choices LoFormalExpr.LoFormalExpr.Initial states.
Proof.
 move=> Initialize.
 have[view _]:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.successful_initial_view choices inputs states Initialize.
 have Root:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view.
 have[WriteOff ReadOff]:=MemoryWidthInitialInactive.MemoryWidthInitialInactive.initial_width_enables_inactive choices inputs states(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view)Initialize Root.
 unfold lo_assert_backend_wbu_checker_assert_19_78.
 apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts 78 choices LoFormalExpr.LoFormalExpr.Initial lo_assert_78_enable lo_assert_78_predicate states x0_top_lookup x0_instance_free)).
 rewrite Root. move=> Enabled. exfalso. exact(WriteOff Enabled).
Qed.
Theorem zero_generated_assert78 choices inputs result:
 generated_lo_run choices inputs=Some result ->LoFormalCircuit.LoFormalCircuit.input_count inputs=0 ->
 lo_assert_backend_wbu_checker_assert_19_78 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run Zero.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result x0_top_lookup Run.
 have Empty:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=[::].
 { by rewrite /LoRunPrefixSamples.LoRunPrefixSamples.samples Zero. }
 rewrite Empty in Execute. cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute.
 injection Execute as Final.
 have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Initial by rewrite /LoFormalCircuit.LoFormalCircuit.observation_phase Zero.
 rewrite Phase -Final. exact(initial_assert78 choices _ initial Initialize).
Qed.
Theorem generated_assert78 choices inputs result:
 generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_19_78 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run Along Support.
 destruct(Nat.eq_dec(LoFormalCircuit.LoFormalCircuit.input_count inputs)0)as[Zero|Nonzero].
 - exact(zero_generated_assert78 choices inputs result Run Zero).
 - have Positive:Nat.lt 0(LoFormalCircuit.LoFormalCircuit.input_count inputs)by lia.
   exact(OriginalMemoryWidthConditionalRun.OriginalMemoryWidthConditionalRun.positive_generated_assert78 choices inputs result Run Along Support Positive).
Qed.
Print Assumptions initial_assert78.
Print Assumptions generated_assert78.
Theorem initial_assert81 choices inputs states:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 lo_assert_backend_wbu_checker_assert_16_81 choices LoFormalExpr.LoFormalExpr.Initial states.
Proof.
 move=> Initialize.
 have[view _]:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.successful_initial_view choices inputs states Initialize.
 have Root:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view.
 have[WriteOff ReadOff]:=MemoryWidthInitialInactive.MemoryWidthInitialInactive.initial_width_enables_inactive choices inputs states(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view)Initialize Root.
 unfold lo_assert_backend_wbu_checker_assert_16_81.
 apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts 81 choices LoFormalExpr.LoFormalExpr.Initial lo_assert_81_enable lo_assert_81_predicate states x0_top_lookup x0_instance_free)).
 rewrite Root. move=> Enabled. exfalso. exact(ReadOff Enabled).
Qed.
Theorem zero_generated_assert81 choices inputs result:
 generated_lo_run choices inputs=Some result ->LoFormalCircuit.LoFormalCircuit.input_count inputs=0 ->
 lo_assert_backend_wbu_checker_assert_16_81 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run Zero.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result x0_top_lookup Run.
 have Empty:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=[::].
 { by rewrite /LoRunPrefixSamples.LoRunPrefixSamples.samples Zero. }
 rewrite Empty in Execute. cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute.
 injection Execute as Final.
 have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Initial by rewrite /LoFormalCircuit.LoFormalCircuit.observation_phase Zero.
 rewrite Phase -Final. exact(initial_assert81 choices _ initial Initialize).
Qed.
Theorem generated_assert81 choices inputs result:
 generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_16_81 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run Along Support.
 destruct(Nat.eq_dec(LoFormalCircuit.LoFormalCircuit.input_count inputs)0)as[Zero|Nonzero].
 - exact(zero_generated_assert81 choices inputs result Run Zero).
 - have Positive:Nat.lt 0(LoFormalCircuit.LoFormalCircuit.input_count inputs)by lia.
   exact(OriginalMemoryWidthConditionalRun.OriginalMemoryWidthConditionalRun.positive_generated_assert81 choices inputs result Run Along Support Positive).
Qed.
Print Assumptions initial_assert81.
Print Assumptions generated_assert81.
End OriginalMemoryWidthConditional.
