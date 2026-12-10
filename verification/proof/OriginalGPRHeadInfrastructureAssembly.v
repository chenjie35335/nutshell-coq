From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require IMPCHeadBankExecutionAssembly IMObservedDIVCommitBoundary PC45ObservedFormatBoundary LoadSynchronizedReceiptRunSlim OriginalGPRPolicyConditional GPRPhaseOriginalResetAssertions GPRPhaseOriginalInitial.
Module OriginalGPRHeadInfrastructureAssembly.
Module Joint:=IMPCHeadBankExecutionAssembly.IMPCHeadBankExecutionAssembly.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Div:=IMObservedDIVCommitBoundary.IMObservedDIVCommitBoundary.
Module Format:=PC45ObservedFormatBoundary.PC45ObservedFormatBoundary.
Module Sync:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.


Module Original:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.
Module B:=GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.

Module Startup:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.
Definition supported_run choices inputs:Prop:=forall initial,
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) /\
 Div.observed_boundary choices inputs initial /\Format.observed_format choices inputs initial /\
 Startup.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).

(* Infrastructure assembly ONLY, not a completed conditional acceptance theorem.
   The first argument must be discharged by the PC implementation proof; it
   is deliberately outside supported_run and cannot be a user environment cut.
   Once that proof exists this adapter covers real zero/nonzero generated runs. *)
Theorem assemble_generated_assertions choices inputs result:
 (forall initial,Joint.initialize choices inputs initial ->Joint.actual_joint_observation_infrastructure choices inputs initial) ->
 generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->supported_run choices inputs ->
 List.Forall(fun row=>B.original_assert(B.number row)choices
 (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result))B.rows.
Proof.
 move=>PCInfrastructure Run Along Support.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result x0_top_lookup Run.
 
 destruct(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)as[|sample tail]eqn:Samples.
 - cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute. injection Execute as Same.
   have Count:=Original.sample_count inputs. rewrite Samples /= in Count.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Initial
    by unfold LoFormalCircuit.LoFormalCircuit.observation_phase;rewrite -Count.
   rewrite Phase -Same. exact(GPRPhaseOriginalInitial.GPRPhaseOriginalInitial.initial_all_assertions choices _ initial Initialize).
 - have Whole:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::tail)++[::]by rewrite Samples cats0.
   have PrefixRun:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::tail)initial=Some(LoCircuit.LoCircuit.final_state result).
   { exact Execute. }
   have InitializeWhole:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
    (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
   { rewrite Samples. exact Initialize. }
   pose proof(Sync.execute_prefix choices inputs initial sample tail[::]
    (LoCircuit.LoCircuit.final_state result)Whole InitializeWhole PrefixRun)as PrefixResult.
   destruct PrefixResult as[current[records[Execution[State Cycle]]]].
   have[Domain[DivBoundary[FormatBoundary ResetDomain]]]:=Support initial InitializeWhole.
   have[events[Ledger Related]]:=Joint.execution_bank choices inputs initial
    (PCInfrastructure initial InitializeWhole)InitializeWhole Along Domain ResetDomain DivBoundary FormatBoundary current records Execution.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices current).
   { have Count:=Original.sample_count inputs. rewrite Samples /= in Count.
     unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Cycle. }
   rewrite Phase -State.
   exact(GPRPhaseOriginalResetAssertions.GPRPhaseOriginalResetAssertions.all_from_reset_phase(P.actual choices current)Related).
Qed.

End OriginalGPRHeadInfrastructureAssembly.
