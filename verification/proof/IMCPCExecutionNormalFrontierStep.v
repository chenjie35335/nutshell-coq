From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportExecutionAncestor FetchRedirectCancellation FetchResetAliases IMCCaptureControlFacts IMCIdleWaitingCursor IMCNoExceptionExecutionDomain IMCPCActualNormalLiveStep IMCPCConcreteCausalLedger IMCPCExecutionCoupledState IMCPCExecutionNormalTransition IMCPCExpectedCursorLedger IMCPCGeneratedCausalLedger IMCPCJointSchema IMCPCNormalRetirementFrontier IMCPCNormalSuccessorFrontier IMCPCRealizedCursorCapture LoRunPrefixSamples LoadSynchronizedReceiptExecution MemoryQueueControlEdge.

Module IMCPCExecutionNormalFrontierStep.
Theorem actual choices inputs initial before after records
 (old:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)
 (next:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices after))=true ->
 is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.step choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after old next ->IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.carries choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before old ->
 IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.carries choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after next.
Proof.
 move=>Init Domain Run Link Core AfterCore NoRedirect Transition Old.
 pose joint:=IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ old.
 pose ledger:=IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.ledger _ _ _ _ old.
 pose advanced:=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ joint).
 pose suffix:=drop(IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.retired_count choices before)(IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.cells _ _ _ _ old).
 have Prepared:IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.entry choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before advanced.1 advanced.2 suffix(IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.cursor _ _ _ _ old)(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes ledger).
 { case Retire:(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before)=>[owner|].
   - have[receipt[Receipt Birth]]:=IMCPCNormalRetirementFrontier.IMCPCNormalRetirementFrontier.actual_birth choices inputs initial before records old owner Run Retire NoRedirect.
     rewrite/advanced/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance AfterCore Retire Receipt /suffix/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.retired_count Retire /IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.entry /=.
     split;first reflexivity. left. exact Birth.
   - rewrite/advanced/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance AfterCore Retire /suffix/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.retired_count Retire drop0. exact Old. }
 have Reset:is_zero(Store.acc 1343%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true.
 { rewrite(FetchResetAliases.FetchResetAliases.shared_reset(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)). exact Core. }
 have Flush:is_zero(Store.acc 47254%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true.
 { have[_[FrontFlush _]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before). by rewrite FrontFlush NoRedirect. }
 have Clear:=IMCIdleWaitingCursor.IMCIdleWaitingCursor.clear_cancel choices before Reset Flush.
 have Align:=IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.payload _ _ _ _ _ _ _ Transition.
 change(IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.entry choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after(IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.replay_pair _ _ _ _ next).1(IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.replay_pair _ _ _ _ next).2(IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.cells _ _ _ _ next)(IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.cursor _ _ _ _ next)(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.ledger _ _ _ _ next))).
 rewrite(IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.replay _ _ _ _ _ _ _ Transition).
 change(IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.entry choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after advanced.1 advanced.2(IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.cells _ _ _ _ next)(IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.cursor _ _ _ _ next)(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.ledger _ _ _ _ next))).
 case NoCapture:(is_zero(Store.acc 47215%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))).
 - have Quiet:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capturingb(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=false by rewrite/IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capturingb Reset Flush NoCapture.
   have Pending:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.ledger _ _ _ _ next)=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes ledger.
   { rewrite(IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.ledger _ _ _ _ _ _ _ Transition). exact(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.quiet_pending _ _ _ Clear Quiet). }
   have NoCF:~IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before).
   { move=>[_[_ Fire]]. by rewrite NoCapture in Fire. }
   have Safe:=IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_step choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before before after records(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_here _ _ _ _)Run Link NoCF Clear.
   rewrite Pending(IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.cursor_quiet _ _ _ _ _ _ _ Transition NoCapture).
   rewrite/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.logical NoCapture cats0 in Align.
   apply(IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.entry_payload _ _ _ _ _ _ _ _ _ _ Align).
   exact(IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.entry_quiet _ _ _ _ _ _ _ _ _ _ Prepared Safe).
 - have Capture:IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)by split;[exact Reset|split;[exact Flush|exact NoCapture]].
   have PC:=IMCPCRealizedCursorCapture.IMCPCRealizedCursorCapture.actual_pc choices(head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records(IMCPCJointSchema.IMCPCJointSchema.cache _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.relay _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.physical_q _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.physical_seed _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.pending _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _ joint)Init(IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.imc_domain _ _ _ Domain)Run(IMCPCJointSchema.IMCPCJointSchema.physical_history _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.cursor_source _ _ _ _ _ joint)Capture.
   rewrite/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.logical NoCapture in Align.
   apply(IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.entry_payload _ _ _ _ _ _ _ _ _ _ Align).
   exact(IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.entry_capture _ _ _ _ _ _ _ _ _ _ _ _ _ Prepared Run Capture PC).
Qed.
End IMCPCExecutionNormalFrontierStep.
