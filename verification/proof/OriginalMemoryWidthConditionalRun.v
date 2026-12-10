From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require LoRunPrefixSamples EXMemoryReferenceSupportedEdgeRun MemoryWidthSupportedEndpointsV2.
Module OriginalMemoryWidthConditionalRun.
(* Only the actual initialized state is constrained. No queue, owner, equality,
   event deadline or reference valid conclusion occurs in this support domain. *)
Definition supported_run choices inputs:Prop := forall initial,
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.uninterrupted_memory_captures choices inputs initial /\
 MemoryCompletionSupportLayer.MemoryCompletionSupportLayer.completion_no_trap_run choices inputs initial /\
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial /\
 MemorySuccessfulReferenceSafetyV2.MemorySuccessfulReferenceSafetyV2.successful_reference_run choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Lemma sample_count inputs:size(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)=LoFormalCircuit.LoFormalCircuit.input_count inputs.
Proof. by rewrite /LoRunPrefixSamples.LoRunPrefixSamples.samples size_map size_iota. Qed.
Theorem positive_generated_assert78 choices inputs result:
 generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 supported_run choices inputs ->Nat.lt 0(LoFormalCircuit.LoFormalCircuit.input_count inputs) ->
 lo_assert_backend_wbu_checker_assert_19_78 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run Along Support Positive.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result x0_top_lookup Run.
 have[Decode[Complete[Pending Safety]]]:=Support initial Initialize.
 have Nonempty:exists sample tail,LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=sample::tail.
 { destruct(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)as[|sample tail]eqn:SampleCase.
   - have Count:=sample_count inputs. rewrite SampleCase /= in Count. lia.
   - exists sample,tail. reflexivity. }
 destruct Nonempty as[sample[tail Samples]].
 have Whole:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::tail)++[::] by rewrite Samples cats0.
 rewrite Samples in Execute.
 have[previous[last_inputs[tokens[stores[entry[labels[cache[query[output[view[Execution Evaluate]]]]]]]]]]]:=EXMemoryReferenceSupportedEdgeRun.EXMemoryReferenceSupportedEdgeRun.execute_nonempty_edge MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices inputs initial sample tail[::](LoCircuit.LoCircuit.final_state result)Whole Initialize Along Execute.
 have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Cycle(size tail).
 { have Count:=sample_count inputs. rewrite Samples /= in Count.
      unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count. }
 rewrite Phase.
 exact(MemoryWidthSupportedEndpointsV2.MemoryWidthSupportedEndpointsV2.supported_write_assert(size tail)view inputs initial tokens stores entry labels cache query output Initialize Along Decode Complete Pending Safety Execution Evaluate).
Qed.
Print Assumptions positive_generated_assert78.
Theorem positive_generated_assert81 choices inputs result:
 generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 supported_run choices inputs ->Nat.lt 0(LoFormalCircuit.LoFormalCircuit.input_count inputs) ->
 lo_assert_backend_wbu_checker_assert_16_81 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run Along Support Positive.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result x0_top_lookup Run.
 have[Decode[Complete[Pending Safety]]]:=Support initial Initialize.
 have Nonempty:exists sample tail,LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=sample::tail.
 { destruct(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)as[|sample tail]eqn:SampleCase.
   - have Count:=sample_count inputs. rewrite SampleCase /= in Count. lia.
   - exists sample,tail. reflexivity. }
 destruct Nonempty as[sample[tail Samples]].
 have Whole:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::tail)++[::] by rewrite Samples cats0.
 rewrite Samples in Execute.
 have[previous[last_inputs[tokens[stores[entry[labels[cache[query[output[view[Execution Evaluate]]]]]]]]]]]:=EXMemoryReferenceSupportedEdgeRun.EXMemoryReferenceSupportedEdgeRun.execute_nonempty_edge MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial sample tail[::](LoCircuit.LoCircuit.final_state result)Whole Initialize Along Execute.
 have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Cycle(size tail).
 { have Count:=sample_count inputs. rewrite Samples /= in Count.
      unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count. }
 rewrite Phase.
 exact(MemoryWidthSupportedEndpointsV2.MemoryWidthSupportedEndpointsV2.supported_read_assert(size tail)view inputs initial tokens stores entry labels cache query output Initialize Along Decode Complete Pending Safety Execution Evaluate).
Qed.
Print Assumptions positive_generated_assert81.
End OriginalMemoryWidthConditionalRun.
