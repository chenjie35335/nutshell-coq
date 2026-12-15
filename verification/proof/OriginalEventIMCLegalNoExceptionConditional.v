From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require IMEventEnableObservation IMCLegalEventNoExceptionStrictRun IMCLegalNoExceptionRunBoundary IMCLegalNoExceptionExecutionDomain LoadSynchronizedReceiptRunSlim LoRunPrefixSamples OriginalGPRPolicyConditional.
Module OriginalEventIMCLegalNoExceptionConditional.
Local Opaque lo_module_0_stmts lo_module_0_ports LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem generated_assertions choices inputs result row:
 generated_lo_run choices inputs=Some result ->IMCLegalNoExceptionRunBoundary.IMCLegalNoExceptionRunBoundary.supported_run choices inputs ->
 IMEventEnableObservation.IMEventEnableObservation.original row choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result x0_top_lookup Run.
 have Domain:=Support initial Initialize.
 destruct(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)as[|sample tail]eqn:Samples.
 - cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute. injection Execute as Same.
   have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Initial by unfold LoFormalCircuit.LoFormalCircuit.observation_phase;rewrite -Count.
   rewrite Phase -Same. exact(IMEventEnableObservation.IMEventEnableObservation.original_initial choices _ initial row Initialize).
 - have Whole:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::tail)++[::]by rewrite Samples cats0.
   have PrefixRun:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::tail)initial=Some(LoCircuit.LoCircuit.final_state result).
   { exact Execute. }
   have InitializeWhole:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
   { rewrite Samples. exact Initialize. }
   have DomainWhole:IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
   { rewrite Samples. exact Domain. }
   have[current[records[Execution[State Cycle]]]]:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix choices inputs initial sample tail[::](LoCircuit.LoCircuit.final_state result)Whole InitializeWhole PrefixRun.
   have Assertion:=IMCLegalEventNoExceptionStrictRun.IMCLegalEventNoExceptionStrictRun.original_at_point choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)InitializeWhole DomainWhole current records Execution row.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).
   { have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
     unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Cycle. }
   rewrite Phase -State. exact Assertion.
Qed.
Theorem generated_assert6 choices inputs result:
 generated_lo_run choices inputs=Some result ->IMCLegalNoExceptionRunBoundary.IMCLegalNoExceptionRunBoundary.supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_91_6 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. exact(generated_assertions choices inputs result IMEventEnableObservation.IMEventEnableObservation.Instruction6). Qed.
Theorem generated_assert7 choices inputs result:
 generated_lo_run choices inputs=Some result ->IMCLegalNoExceptionRunBoundary.IMCLegalNoExceptionRunBoundary.supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_90_7 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. exact(generated_assertions choices inputs result IMEventEnableObservation.IMEventEnableObservation.PC7). Qed.
Theorem generated_assert8 choices inputs result:
 generated_lo_run choices inputs=Some result ->IMCLegalNoExceptionRunBoundary.IMCLegalNoExceptionRunBoundary.supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_89_8 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. exact(generated_assertions choices inputs result IMEventEnableObservation.IMEventEnableObservation.Cause8). Qed.
Theorem generated_assert10 choices inputs result:
 generated_lo_run choices inputs=Some result ->IMCLegalNoExceptionRunBoundary.IMCLegalNoExceptionRunBoundary.supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_87_10 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. exact(generated_assertions choices inputs result IMEventEnableObservation.IMEventEnableObservation.Valid10). Qed.
End OriginalEventIMCLegalNoExceptionConditional.
