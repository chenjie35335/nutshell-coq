From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require IMNoExceptionRunBoundary IMNoExceptionExecutionDomain DUTMTrapCSRIMStrictRun ReferenceMTrapCSRIMStrictRun MTrapCSRAssertionObservation MTrapCSRAssertionInitial FrontendIMInstructionDomain LoadSynchronizedReceiptRunSlim OriginalGPRPolicyConditional LoRunPrefixSamples.
Module OriginalMTrapCSRIMNoExceptionConditional.
Module DUT:=DUTMTrapCSRIMStrictRun.DUTMTrapCSRIMStrictRun.
Module Ref:=ReferenceMTrapCSRIMStrictRun.ReferenceMTrapCSRIMStrictRun.
Module O:=MTrapCSRAssertionObservation.MTrapCSRAssertionObservation.
Module Initial:=MTrapCSRAssertionInitial.MTrapCSRAssertionInitial.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module K:=DUTMTrapCSRBindings.DUTMTrapCSRBindings.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module Sync:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
(* Shared user boundary: frontend65IM, no effective DUT/reference exception
   on valid nonreset samples, and external IRQ sinks zero. Reset samples and
   invalid bubbles remain unrestricted by NoException; no final CSR equality
   or caller software-no-write condition is assumed. *)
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
   have DZero:=DUT.actual_zero choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)InitializeWhole DomainWhole current records Execution kind true.
   have RZero: is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store(P.actual choices current)))=true -> Store.acc(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.output kind)(ActualRegisterLane.ActualRegisterLane.lane_store(P.actual choices current))=zeros 64.
   { move=>Reset. exact(Ref.actual_output_zero choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)InitializeWhole DomainWhole current records Execution Reset kind). }
   have Phase:R.observation_phase inputs=F.Cycle(P.cycle choices current).
   { have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
     unfold R.observation_phase. by rewrite -Count Cycle. }
   rewrite Phase -State. exact(O.original_if_reset_clear(P.actual choices current)kind DZero RZero).
Qed.
Theorem generated_assert33 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_64_33 choices(R.observation_phase inputs)(C.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support K.MEPC). Qed.
Theorem generated_assert32 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_65_32 choices(R.observation_phase inputs)(C.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support K.MCause). Qed.
End OriginalMTrapCSRIMNoExceptionConditional.
Print Assumptions OriginalMTrapCSRIMNoExceptionConditional.generated_assert32.
Print Assumptions OriginalMTrapCSRIMNoExceptionConditional.generated_assert33.
