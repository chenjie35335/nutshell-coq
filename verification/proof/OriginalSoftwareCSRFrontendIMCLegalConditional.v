From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require DUTSoftwareCSRIMCLegalStrictRun ReferenceSoftwareCSRIMCLegalStrictRun SoftwareCSRAssertionObservation SoftwareCSRAssertionInitial FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptRunSlim OriginalGPRPolicyConditional LoRunPrefixSamples.
Module OriginalSoftwareCSRFrontendIMCLegalConditional.
(* Actual frontend IMC input domain. No caller target
   CSR-no-write, result/RF equality, noTrap or reset-seen condition occurs. *)
Definition supported_run choices inputs:Prop:=forall initial,
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Local Opaque lo_module_0_stmts lo_module_0_ports LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem all_generated_assertions choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 forall kind,SoftwareCSRAssertionObservation.SoftwareCSRAssertionObservation.original kind choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support kind.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result x0_top_lookup Run.
 have Domain:=Support initial Initialize.
 destruct(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)as[|sample tail]eqn:Samples.
 - cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute. injection Execute as Same.
   have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Initial by unfold LoFormalCircuit.LoFormalCircuit.observation_phase;rewrite -Count.
   rewrite Phase -Same. exact(SoftwareCSRAssertionInitial.SoftwareCSRAssertionInitial.original_initial choices _ initial kind Initialize).
 - have Whole:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::tail)++[::]by rewrite Samples cats0.
   have PrefixRun:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::tail)initial=Some(LoCircuit.LoCircuit.final_state result).
   { exact Execute. }
   have InitializeWhole:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
    (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
   { rewrite Samples. exact Initialize. }
   have DomainWhole:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
   { rewrite Samples. exact Domain. }
   have[current[records[Execution[State Cycle]]]]:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix choices inputs initial sample tail[::](LoCircuit.LoCircuit.final_state result)Whole InitializeWhole PrefixRun.
   have DZero:=DUTSoftwareCSRIMCLegalStrictRun.DUTSoftwareCSRIMCLegalStrictRun.actual_delayed_zero choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)InitializeWhole DomainWhole current records Execution(SoftwareCSRAssertionObservation.SoftwareCSRAssertionObservation.owner kind).
   have RZero:=ReferenceSoftwareCSRIMCLegalStrictRun.ReferenceSoftwareCSRIMCLegalStrictRun.actual_output_zero choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)InitializeWhole DomainWhole current records Execution(SoftwareCSRAssertionObservation.SoftwareCSRAssertionObservation.owner kind).
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).
   { have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
     unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Cycle. }
   rewrite Phase -State. exact(SoftwareCSRAssertionObservation.SoftwareCSRAssertionObservation.original_from_zero(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)kind DZero RZero).
Qed.
Theorem generated_assert19 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_78_19 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support SoftwareCSRAssertionObservation.SoftwareCSRAssertionObservation.Satp19). Qed.
Theorem generated_assert20 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_77_20 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support SoftwareCSRAssertionObservation.SoftwareCSRAssertionObservation.SScratch20). Qed.
Theorem generated_assert22 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_75_22 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support SoftwareCSRAssertionObservation.SoftwareCSRAssertionObservation.MIE22). Qed.
Theorem generated_assert34 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_63_34 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support SoftwareCSRAssertionObservation.SoftwareCSRAssertionObservation.MIE34). Qed.
Theorem generated_assert26 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_71_26 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support SoftwareCSRAssertionObservation.SoftwareCSRAssertionObservation.STVec26). Qed.
Theorem generated_assert28 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_69_28 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support SoftwareCSRAssertionObservation.SoftwareCSRAssertionObservation.SCounterEn28). Qed.
Theorem generated_assert29 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_68_29 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support SoftwareCSRAssertionObservation.SoftwareCSRAssertionObservation.MIDeleg29). Qed.
Theorem generated_assert30 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_67_30 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support SoftwareCSRAssertionObservation.SoftwareCSRAssertionObservation.MEDeleg30). Qed.
Theorem generated_assert36 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_61_36 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support SoftwareCSRAssertionObservation.SoftwareCSRAssertionObservation.MCounterEn36). Qed.
Theorem generated_assert37 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_60_37 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support SoftwareCSRAssertionObservation.SoftwareCSRAssertionObservation.MTVec37). Qed.
Theorem generated_assert38 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_59_38 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support SoftwareCSRAssertionObservation.SoftwareCSRAssertionObservation.MScratch38). Qed.
End OriginalSoftwareCSRFrontendIMCLegalConditional.
