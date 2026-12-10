From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require DUTSoftwareCSRIMStrictRun ReferenceSoftwareCSRIMStrictRun SoftwareCSRAssertionObservation SoftwareCSRAssertionInitial FrontendIMInstructionDomain LoadSynchronizedReceiptRunSlim OriginalGPRPolicyConditional LoRunPrefixSamples.
Module OriginalSoftwareCSRFrontendIMConditional.
Module DUT:=DUTSoftwareCSRIMStrictRun.DUTSoftwareCSRIMStrictRun.
Module Ref:=ReferenceSoftwareCSRIMStrictRun.ReferenceSoftwareCSRIMStrictRun.
Module O:=SoftwareCSRAssertionObservation.SoftwareCSRAssertionObservation.
Module Initial:=SoftwareCSRAssertionInitial.SoftwareCSRAssertionInitial.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module K:=DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module Sync:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
(* Exactly the requested actual frontend65IM input domain. No caller target
   CSR-no-write, result/RF equality, noTrap or reset-seen condition occurs. *)
Definition supported_run choices inputs:Prop:=forall initial,
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Local Opaque lo_module_0_stmts lo_module_0_ports R.eval_module.
Theorem all_generated_assertions choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 forall kind,O.original kind choices(R.observation_phase inputs)(C.final_state result).
Proof.
 move=>Run Support kind.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result x0_top_lookup Run.
 have Domain:=Support initial Initialize.
 destruct(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)as[|sample tail]eqn:Samples.
 - cbn[R.execute_samples]in Execute. injection Execute as Same.
   have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
   have Phase:R.observation_phase inputs=F.Initial by unfold R.observation_phase;rewrite -Count.
   rewrite Phase -Same. exact(Initial.original_initial choices _ initial kind Initialize).
 - have Whole:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::tail)++[::]by rewrite Samples cats0.
   have PrefixRun:R.execute_samples choices 0[::lo_module_0]0%num(sample::tail)initial=Some(C.final_state result).
   { exact Execute. }
   have InitializeWhole:R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
    (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
   { rewrite Samples. exact Initialize. }
   have DomainWhole:D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
   { rewrite Samples. exact Domain. }
   have[current[records[Execution[State Cycle]]]]:=Sync.execute_prefix choices inputs initial sample tail[::](C.final_state result)Whole InitializeWhole PrefixRun.
   have DZero:=DUT.actual_delayed_zero choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)InitializeWhole DomainWhole current records Execution(O.owner kind).
   have RZero:=Ref.actual_output_zero choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)InitializeWhole DomainWhole current records Execution(O.owner kind).
   have Phase:R.observation_phase inputs=F.Cycle(P.cycle choices current).
   { have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
     unfold R.observation_phase. by rewrite -Count Cycle. }
   rewrite Phase -State. exact(O.original_from_zero(P.actual choices current)kind DZero RZero).
Qed.
Theorem generated_assert19 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_78_19 choices(R.observation_phase inputs)(C.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support O.Satp19). Qed.
Theorem generated_assert20 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_77_20 choices(R.observation_phase inputs)(C.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support O.SScratch20). Qed.
Theorem generated_assert22 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_75_22 choices(R.observation_phase inputs)(C.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support O.MIE22). Qed.
Theorem generated_assert34 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_63_34 choices(R.observation_phase inputs)(C.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support O.MIE34). Qed.
Theorem generated_assert26 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_71_26 choices(R.observation_phase inputs)(C.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support O.STVec26). Qed.
Theorem generated_assert28 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_69_28 choices(R.observation_phase inputs)(C.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support O.SCounterEn28). Qed.
Theorem generated_assert29 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_68_29 choices(R.observation_phase inputs)(C.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support O.MIDeleg29). Qed.
Theorem generated_assert30 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_67_30 choices(R.observation_phase inputs)(C.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support O.MEDeleg30). Qed.
Theorem generated_assert36 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_61_36 choices(R.observation_phase inputs)(C.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support O.MCounterEn36). Qed.
Theorem generated_assert37 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_60_37 choices(R.observation_phase inputs)(C.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support O.MTVec37). Qed.
Theorem generated_assert38 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_59_38 choices(R.observation_phase inputs)(C.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support O.MScratch38). Qed.
End OriginalSoftwareCSRFrontendIMConditional.
Print Assumptions OriginalSoftwareCSRFrontendIMConditional.all_generated_assertions.
