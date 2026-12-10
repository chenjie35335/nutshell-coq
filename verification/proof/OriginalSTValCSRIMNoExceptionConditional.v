From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require IMNoExceptionRunBoundary IMNoExceptionExecutionDomain DUTTValCSRIMStrictRun ReferenceSTValCSRIMStrictRun TValCSRAssertionObservation TValCSRAssertionInitial FrontendIMInstructionDomain LoadSynchronizedReceiptRunSlim OriginalGPRPolicyConditional LoRunPrefixSamples.
Module OriginalSTValCSRIMNoExceptionConditional.
Module DUT:=DUTTValCSRIMStrictRun.DUTTValCSRIMStrictRun.
Module Ref:=ReferenceSTValCSRIMStrictRun.ReferenceSTValCSRIMStrictRun.
Module O:=TValCSRAssertionObservation.TValCSRAssertionObservation.
Module Initial:=TValCSRAssertionInitial.TValCSRAssertionInitial.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module K:=DUTTValCSRBindings.DUTTValCSRBindings.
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
 O.original K.STVal choices(R.observation_phase inputs)(C.final_state result).
Proof.
 move=>Run Support.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result x0_top_lookup Run.
 have Domain:=Support initial Initialize.
 destruct(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)as[|sample tail]eqn:Samples.
 - cbn[R.execute_samples]in Execute. injection Execute as Same.
   have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
   have Phase:R.observation_phase inputs=F.Initial by unfold R.observation_phase;rewrite -Count.
   rewrite Phase -Same. exact(Initial.original_initial choices _ initial K.STVal Initialize).
 - have Whole:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::tail)++[::]by rewrite Samples cats0.
   have PrefixRun:R.execute_samples choices 0[::lo_module_0]0%num(sample::tail)initial=Some(C.final_state result).
   { exact Execute. }
   have InitializeWhole:R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
    (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
   { rewrite Samples. exact Initialize. }
   have DomainWhole:D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
   { rewrite Samples. exact Domain. }
   have[current[records[Execution[State Cycle]]]]:=Sync.execute_prefix choices inputs initial sample tail[::](C.final_state result)Whole InitializeWhole PrefixRun.
   have DZero:=DUT.actual_zero choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)InitializeWhole DomainWhole current records Execution K.STVal true.
   have RZero: is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store(P.actual choices current)))=true -> Store.acc(ReferenceTValCSRBindings.ReferenceTValCSRBindings.output K.STVal)(ActualRegisterLane.ActualRegisterLane.lane_store(P.actual choices current))=zeros 64.
   { move=>Reset. exact(Ref.actual_output_zero choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)InitializeWhole DomainWhole current records Execution Reset). }
   have Phase:R.observation_phase inputs=F.Cycle(P.cycle choices current).
   { have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
     unfold R.observation_phase. by rewrite -Count Cycle. }
   rewrite Phase -State. exact(O.original_if_reset_clear(P.actual choices current)K.STVal DZero RZero).
Qed.
Theorem generated_assert24 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_73_24 choices(R.observation_phase inputs)(C.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support). Qed.
End OriginalSTValCSRIMNoExceptionConditional.
Print Assumptions OriginalSTValCSRIMNoExceptionConditional.generated_assert24.
