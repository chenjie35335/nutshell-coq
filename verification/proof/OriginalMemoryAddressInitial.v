From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances.
From NutProof Require LoRunPrefixSamples MemoryWidthInitialInactiveSnapshot MemoryWidthInitialInactiveValues MemoryStoreAddressEnableWidthGate MemoryLoadAddressEnableWidthGate.
Module OriginalMemoryAddressInitial.
Theorem initial_assert80 choices inputs states:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 lo_assert_backend_wbu_checker_assert_17_80 choices LoFormalExpr.LoFormalExpr.Initial states.
Proof.
 move=> Initialize.
 have[view _]:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.successful_initial_view choices inputs states Initialize.
 have Root:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view.
 have Zero:=MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.store_valid_zero view Initialize.
 have WriteOff:=MemoryStoreAddressEnableWidthGate.MemoryStoreAddressEnableWidthGate.address_false_not_enabled choices LoFormalExpr.LoFormalExpr.Initial(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view)Zero.
 unfold lo_assert_backend_wbu_checker_assert_17_80.
 apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts 80 choices LoFormalExpr.LoFormalExpr.Initial lo_assert_80_enable lo_assert_80_predicate states x0_top_lookup x0_instance_free)).
 rewrite Root. move=> Enabled. exfalso. exact(WriteOff Enabled).
Qed.
Theorem zero_generated_assert80 choices inputs result:
 generated_lo_run choices inputs=Some result ->LoFormalCircuit.LoFormalCircuit.input_count inputs=0 ->
 lo_assert_backend_wbu_checker_assert_17_80 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run Zero.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result x0_top_lookup Run.
 have Empty:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=[::].
 { by rewrite /LoRunPrefixSamples.LoRunPrefixSamples.samples Zero. }
 rewrite Empty in Execute. cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute.
 injection Execute as Final.
 have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Initial by rewrite /LoFormalCircuit.LoFormalCircuit.observation_phase Zero.
 rewrite Phase -Final. exact(initial_assert80 choices _ initial Initialize).
Qed.
Theorem initial_assert82 choices inputs states:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 lo_assert_backend_wbu_checker_assert_15_82 choices LoFormalExpr.LoFormalExpr.Initial states.
Proof.
 move=> Initialize.
 have[view _]:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.successful_initial_view choices inputs states Initialize.
 have Root:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view.
 have Zero:=MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.load_valid_zero view Initialize.
 have WriteOff:=MemoryLoadAddressEnableWidthGate.MemoryLoadAddressEnableWidthGate.address_false_not_enabled choices LoFormalExpr.LoFormalExpr.Initial(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view)Zero.
 unfold lo_assert_backend_wbu_checker_assert_15_82.
 apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts 82 choices LoFormalExpr.LoFormalExpr.Initial lo_assert_82_enable lo_assert_82_predicate states x0_top_lookup x0_instance_free)).
 rewrite Root. move=> Enabled. exfalso. exact(WriteOff Enabled).
Qed.
Theorem zero_generated_assert82 choices inputs result:
 generated_lo_run choices inputs=Some result ->LoFormalCircuit.LoFormalCircuit.input_count inputs=0 ->
 lo_assert_backend_wbu_checker_assert_15_82 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run Zero.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result x0_top_lookup Run.
 have Empty:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=[::].
 { by rewrite /LoRunPrefixSamples.LoRunPrefixSamples.samples Zero. }
 rewrite Empty in Execute. cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute.
 injection Execute as Final.
 have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Initial by rewrite /LoFormalCircuit.LoFormalCircuit.observation_phase Zero.
 rewrite Phase -Final. exact(initial_assert82 choices _ initial Initialize).
Qed.
Print Assumptions initial_assert80.
Print Assumptions initial_assert82.
End OriginalMemoryAddressInitial.
