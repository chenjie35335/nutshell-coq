From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require ReferenceSoftwareCSRIMCLegalStrictRun FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptRunSlim OriginalGPRPolicyConditional LoRunPrefixSamples.
From NutProof Require MemoryWidthInitialInactiveValues IMCLegalReferenceMemoryNormalization.
From NutTLBAddresses Require AddressObservation AddressCone AddressPaths.
Module AddressEndpoints.
Definition supported_run choices inputs:Prop:=forall initial,
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Local Opaque lo_module_0_stmts lo_module_0_ports LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem all_generated_assertions choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 AddressObservation.AddressObservation.originals choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result x0_top_lookup Run.
 have Domain:=Support initial Initialize.
 destruct(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)as[|sample tail]eqn:Samples.
 - cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute. injection Execute as Same.
   have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Initial by unfold LoFormalCircuit.LoFormalCircuit.observation_phase;rewrite -Count.
   rewrite Phase -Same. 
   have[view _]:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.successful_initial_view choices _ initial Initialize.
   have Zero:=MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.checker_zero view Initialize.
   apply(AddressObservation.AddressObservation.cleared choices _ _ _ (MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view)).
   + apply(AddressCone.AddressCone.valid0 (MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.nodes view)(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.connections view)). left. unfold AddressCone.AddressCone.off. rewrite Zero. reflexivity.
   + apply(AddressCone.AddressCone.valid1 (MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.nodes view)(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.connections view)). left. unfold AddressCone.AddressCone.off. rewrite Zero. reflexivity.
   + apply(AddressCone.AddressCone.valid2 (MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.nodes view)(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.connections view)). left. unfold AddressCone.AddressCone.off. rewrite Zero. reflexivity.
 - have Whole:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::tail)++[::]by rewrite Samples cats0.
   have PrefixRun:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::tail)initial=Some(LoCircuit.LoCircuit.final_state result).
   { exact Execute. }
   have InitializeWhole:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
    (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
   { rewrite Samples. exact Initialize. }
   have DomainWhole:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
   { rewrite Samples. exact Domain. }
   have[current[records[Execution[State Cycle]]]]:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix choices inputs initial sample tail[::](LoCircuit.LoCircuit.final_state result)Whole InitializeWhole PrefixRun.
   have Satp:=ReferenceSoftwareCSRIMCLegalStrictRun.ReferenceSoftwareCSRIMCLegalStrictRun.actual_zero choices _ initial _ InitializeWhole DomainWhole current records Execution DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp.
   pose view:=(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current).
   have Root:=IMCLegalReferenceMemoryNormalization.IMCLegalReferenceMemoryNormalization.actual_satp_root view Satp.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).
   { have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count inputs. rewrite Samples /= in Count.
     unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Cycle. }
   rewrite Phase -State. 
   apply(AddressObservation.AddressObservation.cleared choices _ _ _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view)).
   + apply(AddressCone.AddressCone.valid0 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view)(ActualFlatEdgeView.ActualFlatEdgeView.view_connections view)). right. exact(AddressPaths.AddressPaths.path0 view Root).
   + apply(AddressCone.AddressCone.valid1 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view)(ActualFlatEdgeView.ActualFlatEdgeView.view_connections view)). right. exact(AddressPaths.AddressPaths.path1 view Root).
   + apply(AddressCone.AddressCone.valid2 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view)(ActualFlatEdgeView.ActualFlatEdgeView.view_connections view)). right. exact(AddressPaths.AddressPaths.path2 view Root).
Qed.
Theorem generated_assert83 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_14_83 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. have H:=all_generated_assertions choices inputs result Run Support. exact(proj1 H). Qed.
Theorem generated_assert84 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_13_84 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. have H:=all_generated_assertions choices inputs result Run Support. exact(proj1(proj2 H)). Qed.
Theorem generated_assert85 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_12_85 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Support. have H:=all_generated_assertions choices inputs result Run Support. exact(proj2(proj2 H)). Qed.
Print Assumptions all_generated_assertions.
End AddressEndpoints.
