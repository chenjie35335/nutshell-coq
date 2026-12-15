From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCCompressedMemoryVMZero IMCReferenceMemoryNormalization IMNoExceptionMemoryReachedPoint IMCNoExceptionExecutionDomain ReferenceSoftwareCSRIMCStrictRun ReferenceCompressedMemoryReportAddress CompressedMemoryDecodeSelection LoRunPrefixSamples.
Module IMCCompressedMemoryVMOff.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem reached_all_vm_off choices inputs initial id source:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source ->
 all(fun gate=>is_zero(Store.acc gate source))IMCCompressedMemoryVMZero.IMCCompressedMemoryVMZero.gates=true.
Proof.
 move=>Init Domain Reached.
 have[current[records[Execution[Cycle Source]]]]:=IMNoExceptionMemoryReachedPoint.IMNoExceptionMemoryReachedPoint.recover choices inputs initial id source Init Reached.
 have Satp:=ReferenceSoftwareCSRIMCStrictRun.ReferenceSoftwareCSRIMCStrictRun.actual_zero choices _ initial _ Init(IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.imc_domain choices _ _ Domain)current records Execution DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp.
 have Root:=IMCReferenceMemoryNormalization.IMCReferenceMemoryNormalization.actual_satp_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Satp.
 rewrite Source. exact(IMCCompressedMemoryVMZero.IMCCompressedMemoryVMZero.actual_all_vm_off(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Root).
Qed.
Theorem reached_vm_off choices inputs initial id source op:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source ->
 is_zero(Store.acc(ReferenceCompressedMemoryReportAddress.ReferenceCompressedMemoryReportAddress.vm_gate op)source)=true.
Proof.
 move=>Init Domain Reached.
 have All:=reached_all_vm_off choices inputs initial id source Init Domain Reached.
 apply(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ All).
 destruct op;cbn[ReferenceCompressedMemoryReportAddress.ReferenceCompressedMemoryReportAddress.vm_gate IMCCompressedMemoryVMZero.IMCCompressedMemoryVMZero.gates List.In];tauto.
Qed.
End IMCCompressedMemoryVMOff.
