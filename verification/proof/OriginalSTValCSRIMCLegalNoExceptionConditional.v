From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require IMCLegalNoExceptionRunBoundary IMCLegalNoExceptionExecutionDomain DUTTValCSRIMCLegalStrictRun ReferenceSTValCSRIMCLegalStrictRun TValCSRAssertionObservation TValCSRAssertionInitial FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptRunSlim OriginalGPRPolicyConditional LoRunPrefixSamples.
Module OriginalSTValCSRIMCLegalNoExceptionConditional.
(* Shared user boundary: RV64IM plus ordinary legal C, no effective exception on valid nonreset
   DUT/reference samples, external IRQ sinks zero. Invalid bubbles and reset
   samples retain arbitrary candidates; no final CSR equality is assumed. *)
Definition supported_run:=IMCLegalNoExceptionRunBoundary.IMCLegalNoExceptionRunBoundary.supported_run.
Local Opaque lo_module_0_stmts lo_module_0_ports LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem all_generated_assertions choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 TValCSRAssertionObservation.TValCSRAssertionObservation.original DUTTValCSRBindings.DUTTValCSRBindings.STVal choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result x0_top_lookup Run.
 have Domain:=Support initial Initialize.
 destruct(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)as[|sample tail]eqn:Samples.
 - cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute. injection Execute as Same.
   have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Initial by unfold LoFormalCircuit.LoFormalCircuit.observation_phase;rewrite -Count.
   rewrite Phase -Same. exact(TValCSRAssertionInitial.TValCSRAssertionInitial.original_initial choices _ initial DUTTValCSRBindings.DUTTValCSRBindings.STVal Initialize).
 - have Whole:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::tail)++[::]by rewrite Samples cats0.
   have PrefixRun:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::tail)initial=Some(LoCircuit.LoCircuit.final_state result).
   { exact Execute. }
   have InitializeWhole:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
    (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
   { rewrite Samples. exact Initialize. }
   have DomainWhole:IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
   { rewrite Samples. exact Domain. }
   have[current[records[Execution[State Cycle]]]]:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix choices inputs initial sample tail[::](LoCircuit.LoCircuit.final_state result)Whole InitializeWhole PrefixRun.
   have DZero:=DUTTValCSRIMCLegalStrictRun.DUTTValCSRIMCLegalStrictRun.actual_zero choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)InitializeWhole DomainWhole current records Execution DUTTValCSRBindings.DUTTValCSRBindings.STVal true.
   have RZero: is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true -> Store.acc(ReferenceTValCSRBindings.ReferenceTValCSRBindings.output DUTTValCSRBindings.DUTTValCSRBindings.STVal)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros 64.
   { move=>Reset. exact(ReferenceSTValCSRIMCLegalStrictRun.ReferenceSTValCSRIMCLegalStrictRun.actual_output_zero choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)InitializeWhole DomainWhole current records Execution Reset). }
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).
   { have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
     unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Cycle. }
   rewrite Phase -State. exact(TValCSRAssertionObservation.TValCSRAssertionObservation.original_if_reset_clear(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)DUTTValCSRBindings.DUTTValCSRBindings.STVal DZero RZero).
Qed.
Theorem generated_assert24 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_73_24 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support). Qed.
End OriginalSTValCSRIMCLegalNoExceptionConditional.
