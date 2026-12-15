From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances LoExpressionFacts.
From NutProof Require IMCOriginalPC45HeadAssertion IMCPCHeadBankExecutionAssembly IMCWeakJointRFComponent IMCPC45ObservedFormatBoundary LoadSynchronizedReceiptRunSlim OriginalGPRPolicyConditional GPRPhaseOriginalResetAssertions GPRPhaseOriginalInitial.
Module IMCOriginalPC45HeadInfrastructureAssembly.












Definition supported_run choices inputs:Prop:=forall initial,
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 NutProof.IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) /\
 NutProof.IMCWeakJointRFComponent.IMCWeakJointRFComponent.div_admissible choices inputs initial /\NutProof.IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.observed_format choices inputs initial /\
 NutProof.IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).

Local Opaque lo_module_0_stmts lo_module_0_ports TE.vtyp.
Theorem initial_assertion choices inputs states:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 lo_assert_backend_wbu_checker_assert_52_45 choices LoFormalExpr.LoFormalExpr.Initial states.
Proof.
 move=>Init.
 have[view _]:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.successful_initial_view choices inputs states Init.
 have Root:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view.
 have Zero:=GPRPhaseOriginalInitial.GPRPhaseOriginalInitial.initial_commit_zero choices inputs states _ Init Root.
 unfold lo_assert_backend_wbu_checker_assert_52_45.
 apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts 45 choices LoFormalExpr.LoFormalExpr.Initial lo_assert_45_enable lo_assert_45_predicate states x0_top_lookup x0_instance_free)).
 rewrite Root. move=>[_ Enabled]. exfalso.
 change(LoFormalExpr.LoFormalExpr.formal_value choices LoFormalExpr.LoFormalExpr.Initial[::](LoFormalExpr.LoFormalExpr.PropertyEnable 45)lo_assert_45_enable(LoCircuit.LoCircuit.current_values(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view))X0TypeEnvironment.X0TypeEnvironment.canonical_types=Some[::true])in Enabled.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value lo_assert_45_enable choices LoFormalExpr.LoFormalExpr.Initial[::](LoFormalExpr.LoFormalExpr.PropertyEnable 45)_ X0TypeEnvironment.X0TypeEnvironment.canonical_types(erefl true))in Enabled.
 unfold lo_assert_45_enable in Enabled. rewrite !value_binary in Enabled.
 cbn[LoFirrtl.type_of_fexpr]in Enabled.
 rewrite X0TypeEnvironment.X0TypeEnvironment.x0_canonical_commit_type IMCOriginalPC45HeadAssertion.IMCOriginalPC45HeadAssertion.canonical_guard !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Zero in Enabled.
 cbn[LoFirrtl.ebinop_op]in Enabled.
 destruct(Store.acc 8707%num(LoCircuit.LoCircuit.current_values(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view)))as[|bit tail];try discriminate Enabled.
Qed.
(* Infrastructure assembly ONLY, not a completed conditional acceptance theorem.
   The first argument must be discharged by the PC implementation proof; it
   is deliberately outside supported_run and cannot be a user environment cut.
   Once that proof exists this adapter covers real zero/nonzero generated runs. *)
Theorem assemble_generated_assertions choices inputs result:
 (forall initial,NutProof.IMCPCHeadBankExecutionAssembly.IMCPCHeadBankExecutionAssembly.initialize choices inputs initial ->NutProof.IMCPCHeadBankExecutionAssembly.IMCPCHeadBankExecutionAssembly.actual_joint_observation_infrastructure choices inputs initial) ->
 generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_52_45 choices
 (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>PCInfrastructure Run Along Support.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result x0_top_lookup Run.
 
 destruct(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)as[|sample tail]eqn:Samples.
 - cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute. injection Execute as Same.
   have Count:=NutProof.OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Initial
    by unfold LoFormalCircuit.LoFormalCircuit.observation_phase;rewrite -Count.
   rewrite Phase -Same. exact(initial_assertion choices _ initial Initialize).
 - have Whole:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::tail)++[::]by rewrite Samples cats0.
   have PrefixRun:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::tail)initial=Some(LoCircuit.LoCircuit.final_state result).
   { exact Execute. }
   have InitializeWhole:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
    (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
   { rewrite Samples. exact Initialize. }
   pose proof(NutProof.LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix choices inputs initial sample tail[::]
    (LoCircuit.LoCircuit.final_state result)Whole InitializeWhole PrefixRun)as PrefixResult.
   destruct PrefixResult as[current[records[Execution[State Cycle]]]].
   have[Domain[DivBoundary[FormatBoundary ResetDomain]]]:=Support initial InitializeWhole.
   have Asserted:=IMCOriginalPC45HeadAssertion.IMCOriginalPC45HeadAssertion.original_at_point choices inputs initial current records
    (PCInfrastructure initial InitializeWhole)InitializeWhole Along Domain ResetDomain DivBoundary FormatBoundary Execution.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).
   { have Count:=NutProof.OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
     unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Cycle. }
   rewrite Phase -State.
   exact Asserted.
Qed.

End IMCOriginalPC45HeadInfrastructureAssembly.
