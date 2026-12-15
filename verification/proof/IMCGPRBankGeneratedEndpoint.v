From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCMemoryBankExecution GPRPhaseOriginalResetAssertions GPRPhaseOriginalInitial GPRPhaseOriginalBindings LoadSynchronizedReceiptRunSlim OriginalGPRPolicyConditional OriginalX0Assertion.

Module IMCGPRBankGeneratedEndpoint.
Definition initialize choices inputs initial:=
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
(* The only memory restrictions concern the payload/address at the actual
   comparison enables. The RF bank remains an internal theorem premise. *)

Theorem generated_assertions choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (forall initial,initialize choices inputs initial ->IMCMemoryBankExecution.IMCMemoryBankExecution.bank_execution choices inputs initial) ->
 List.Forall(fun row=>GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.original_assert(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number row)choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result))GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows.
Proof.
 move=>Run Banks.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result OriginalX0Assertion.x0_top_lookup Run.
 have Init:initialize choices inputs initial:=Initialize.
 destruct(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)as[|sample tail]eqn:Samples.
 - cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute. injection Execute as Same.
   have Count:LoFormalCircuit.LoFormalCircuit.input_count inputs=0.
   { have E:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples in E. symmetry. exact E. }
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Initial by unfold LoFormalCircuit.LoFormalCircuit.observation_phase;rewrite Count.
   rewrite Phase -Same. exact(GPRPhaseOriginalInitial.GPRPhaseOriginalInitial.initial_all_assertions choices _ initial Initialize).
 - have Whole:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::tail)++[::]by rewrite Samples cats0.
   have InitWhole:initialize choices inputs initial:=Init.
   have[current[records[Execution[State Cycle]]]]:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix choices inputs initial sample tail[::](LoCircuit.LoCircuit.final_state result)Whole InitWhole Execute.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).
   { have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
     unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Cycle. }
   have Bank:=Banks initial Init current records Execution.
   rewrite Phase -State.
   exact(GPRPhaseOriginalResetAssertions.GPRPhaseOriginalResetAssertions.all_from_reset_phase(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Bank).
Qed.
End IMCGPRBankGeneratedEndpoint.
