From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require IMCExceptionStatusRun.
From NutProof Require IMStartupResetExecutionDomain FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptRunSlim LoRunPrefixSamples.
From NutProof Require IMCExceptionCSRChecks.
Module IMCExceptionStatusEndpoints.

(* No event exclusions. IRQ wiring, return controls, delegation, mode,
   status and the checker delay are internal facts. *)
Definition supported_run choices inputs : Prop := forall initial,
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::]
   (head (LoCircuit.LoCircuit.zero_sample lo_module_0_ports) (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true = Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) /\
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Local Opaque lo_module_0_stmts lo_module_0_ports LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem all_generated_assertions choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 forall kind,IMCExceptionCSRChecks.IMCExceptionCSRChecks.original (IMCExceptionCSRChecks.IMCExceptionCSRChecks.Status kind) choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support kind.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result x0_top_lookup Run.
 have [Domain Startup]:=Support initial Initialize.
 case Samples:(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)=>[|sample tail] in Execute.
 - cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute. injection Execute as Same.
   have Count:=IMCExceptionCSRChecks.IMCExceptionCSRChecks.sample_count inputs. rewrite Samples /= in Count.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Initial by unfold LoFormalCircuit.LoFormalCircuit.observation_phase;rewrite -Count.
   rewrite Phase -Same. exact(IMCExceptionCSRChecks.IMCExceptionCSRChecks.original_initial choices _ initial (IMCExceptionCSRChecks.IMCExceptionCSRChecks.Status kind) Initialize).
 - have Whole:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::tail)++[::]by rewrite Samples cats0.
   have[current[records[Execution[State Cycle]]]]:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix choices inputs initial sample tail[::](LoCircuit.LoCircuit.final_state result)Whole Initialize Execute.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).
   { have Count:=IMCExceptionCSRChecks.IMCExceptionCSRChecks.sample_count inputs. rewrite Samples /= in Count.
     unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Cycle. }
   rewrite Phase -State. exact(IMCExceptionStatusRun.IMCExceptionStatusRun.original_at_point choices inputs initial Initialize Domain Startup current records Execution kind).
Qed.
Theorem generated_assert23 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_74_23 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support IMCExceptionCSRChecks.IMCExceptionCSRChecks.SStatus). Qed.
Theorem generated_assert39 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_58_39 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. exact(all_generated_assertions choices inputs result Run Support IMCExceptionCSRChecks.IMCExceptionCSRChecks.MStatus). Qed.
Print Assumptions all_generated_assertions.
Print Assumptions generated_assert23.
Print Assumptions generated_assert39.
End IMCExceptionStatusEndpoints.

