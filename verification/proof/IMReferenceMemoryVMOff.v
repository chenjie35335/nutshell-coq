From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMReferenceMemoryVMZero IMReferenceMemoryNormalization IMNoExceptionMemoryReachedPoint IMNoExceptionExecutionDomain ReferenceSoftwareCSRIMStrictRun ReferenceMemoryStoresAddress ReferenceMemoryOrdinaryLoadsAddress LoRunPrefixSamples.
Module IMReferenceMemoryVMOff.







Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem reached_all_vm_off choices inputs initial id source:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source ->
 all(fun gate=>is_zero(Store.acc gate source))IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates=true.
Proof.
 move=>Init Domain Reached.
 have[current[records[Execution[Cycle Source]]]]:=IMNoExceptionMemoryReachedPoint.IMNoExceptionMemoryReachedPoint.recover choices inputs initial id source Init Reached.
 have Satp:=ReferenceSoftwareCSRIMStrictRun.ReferenceSoftwareCSRIMStrictRun.actual_zero choices _ initial _ Init(IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.im_domain choices _ _ Domain)current records Execution DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp.
 have Root:=IMReferenceMemoryNormalization.IMReferenceMemoryNormalization.actual_satp_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Satp.
 rewrite Source. exact(IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.actual_all_vm_off(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Root).
Qed.
Theorem reached_store_vm_off choices inputs initial id source n:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source ->n<4 ->
 is_zero(Store.acc(ReferenceMemoryStoresAddress.ReferenceMemoryStoresAddress.vm_gate n)source)=true.
Proof.
 move=>Init Domain Reached Bound.
 have All:=reached_all_vm_off choices inputs initial id source Init Domain Reached.
 apply(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ All).
 destruct n as[|[|[|[|n]]]];try discriminate Bound;cbn[ReferenceMemoryStoresAddress.ReferenceMemoryStoresAddress.vm_gate IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates nth List.In];tauto.
Qed.
Theorem reached_load_vm_off choices inputs initial id source n:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source ->n<7 ->
 is_zero(Store.acc(ReferenceMemoryOrdinaryLoadsAddress.ReferenceMemoryOrdinaryLoadsAddress.vm_gate n)source)=true.
Proof.
 move=>Init Domain Reached Bound.
 have All:=reached_all_vm_off choices inputs initial id source Init Domain Reached.
 apply(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ All).
 destruct n as[|[|[|[|[|[|[|n]]]]]]];try discriminate Bound;cbn[ReferenceMemoryOrdinaryLoadsAddress.ReferenceMemoryOrdinaryLoadsAddress.vm_gate IMReferenceMemoryVMZero.IMReferenceMemoryVMZero.gates nth List.In];tauto.
Qed.
End IMReferenceMemoryVMOff.
Print Assumptions IMReferenceMemoryVMOff.reached_store_vm_off.
Print Assumptions IMReferenceMemoryVMOff.reached_load_vm_off.
