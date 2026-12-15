From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptRunSlim OriginalGPRPolicyConditional LoRunPrefixSamples.
From NutTLBAddresses Require FieldRun FieldObservation FieldInitial.
Module FieldEndpoints.
Definition supported_run choices inputs:Prop:=forall initial,
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Local Opaque lo_module_0_stmts lo_module_0_ports LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem all_generated_assertions choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 forall kind,FieldObservation.FieldObservation.original kind choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support kind.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result x0_top_lookup Run.
 have Domain:=Support initial Initialize.
 destruct(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)as[|sample tail]eqn:Samples.
 - cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute. injection Execute as Same.
   have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Initial by unfold LoFormalCircuit.LoFormalCircuit.observation_phase;rewrite -Count.
   rewrite Phase -Same. exact(FieldInitial.FieldInitial.initial choices _ initial kind Initialize).
 - have Whole:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::tail)++[::]by rewrite Samples cats0.
   have PrefixRun:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::tail)initial=Some(LoCircuit.LoCircuit.final_state result).
   { exact Execute. }
   have InitializeWhole:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
    (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
   { rewrite Samples. exact Initialize. }
   have DomainWhole:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
   { rewrite Samples. exact Domain. }
   have[current[records[Execution[State Cycle]]]]:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix choices inputs initial sample tail[::](LoCircuit.LoCircuit.final_state result)Whole InitializeWhole PrefixRun.
   have Zero:=FieldRun.FieldRun.actual_zero choices _ initial _ InitializeWhole DomainWhole current records Execution kind.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).
   { have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
     unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Cycle. }
   rewrite Phase -State. exact(FieldObservation.FieldObservation.actual(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)kind Zero).
Qed.
Theorem generated_assert86 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_11_86 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support FieldBindings.FieldBindings.F86). Qed.
Theorem generated_assert87 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_10_87 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support FieldBindings.FieldBindings.F87). Qed.
Theorem generated_assert88 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_9_88 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support FieldBindings.FieldBindings.F88). Qed.
Theorem generated_assert89 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_8_89 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support FieldBindings.FieldBindings.F89). Qed.
Theorem generated_assert90 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_7_90 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support FieldBindings.FieldBindings.F90). Qed.
Theorem generated_assert91 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_6_91 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support FieldBindings.FieldBindings.F91). Qed.
Theorem generated_assert92 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_5_92 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support FieldBindings.FieldBindings.F92). Qed.
Theorem generated_assert93 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_4_93 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support FieldBindings.FieldBindings.F93). Qed.
Theorem generated_assert95 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_2_95 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support FieldBindings.FieldBindings.F95). Qed.
Theorem generated_assert96 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_1_96 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support FieldBindings.FieldBindings.F96). Qed.
Theorem generated_assert97 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_97 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support FieldBindings.FieldBindings.F97). Qed.
Print Assumptions all_generated_assertions.
End FieldEndpoints.
