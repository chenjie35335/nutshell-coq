From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require IMNoExceptionRunBoundary IMNoExceptionExecutionDomain MstatusNoExceptionObservedRun MstatusCSRAssertionObservation MstatusCSRAssertionInitial FrontendIMInstructionDomain LoadSynchronizedReceiptRunSlim OriginalGPRPolicyConditional LoRunPrefixSamples.
Module OriginalMstatusCSRIMNoExceptionConditional.
Module Obs:=MstatusNoExceptionObservedRun.MstatusNoExceptionObservedRun.

Module O:=MstatusCSRAssertionObservation.MstatusCSRAssertionObservation.
Module Initial:=MstatusCSRAssertionInitial.MstatusCSRAssertionInitial.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module K:=O.K.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module Sync:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
(* Shared user boundary: IM65, no effective exception on valid nonreset
   DUT/reference samples, external IRQ sinks zero. Invalid bubbles and reset
   samples retain arbitrary candidates; no final CSR equality is assumed. *)
Definition supported_run:=IMNoExceptionRunBoundary.IMNoExceptionRunBoundary.supported_run.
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
   have Phase:R.observation_phase inputs=F.Cycle(P.cycle choices current).
   { have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
     unfold R.observation_phase. by rewrite -Count Cycle. }
   rewrite Phase -State. exact(Obs.original_at_point choices inputs initial current records InitializeWhole DomainWhole Execution kind).
Qed.
Theorem generated_assert23 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_74_23 choices(R.observation_phase inputs)(C.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support K.SStatus). Qed.
Theorem generated_assert39 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_58_39 choices(R.observation_phase inputs)(C.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support K.MStatus). Qed.
End OriginalMstatusCSRIMNoExceptionConditional.
Print Assumptions OriginalMstatusCSRIMNoExceptionConditional.generated_assert23.
Print Assumptions OriginalMstatusCSRIMNoExceptionConditional.generated_assert39.
