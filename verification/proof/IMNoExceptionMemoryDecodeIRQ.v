From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionMemoryReachedPoint IMNoExceptionExecutionDomain DUTSoftwareCSRIMStrictRun DUTSoftwareCSRBindings IMInterruptMaskLocal DUTMemoryReportWidthOwnerExecution LoRunPrefixSamples ActualRegisterLane.
Module IMNoExceptionMemoryDecodeIRQ.







Theorem reached_decoder_irq_zero choices inputs initial id source:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source ->
 Store.acc 48349%num source=zeros 12.
Proof.
 move=>Init Domain Reached.
 have[current[records[Execution[Cycle Source]]]]:=IMNoExceptionMemoryReachedPoint.IMNoExceptionMemoryReachedPoint.recover choices inputs initial id source Init Reached.
 have MIE:=DUTSoftwareCSRIMStrictRun.DUTSoftwareCSRIMStrictRun.actual_zero choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)Init(IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.im_domain choices _ _ Domain)current records Execution DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MIE.
 rewrite Source. exact(IMInterruptMaskLocal.IMInterruptMaskLocal.decoder_vector_zero(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)MIE).
Qed.
End IMNoExceptionMemoryDecodeIRQ.
Print Assumptions IMNoExceptionMemoryDecodeIRQ.reached_decoder_irq_zero.
