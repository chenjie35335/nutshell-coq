From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCNormalSuccessorFrontier IMPCRealizedCursorCapture FetchResetAliases FetchRedirectCancellation.
Module IMPCExecutionNormalFrontierStep.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module K:=IMPCJointSchema.IMPCJointSchema.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module Gen:=IMPCGeneratedCausalLedger.IMPCGeneratedCausalLedger.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module NT:=IMPCExecutionNormalTransition.IMPCExecutionNormalTransition.
Module SF:=IMPCNormalSuccessorFrontier.IMPCNormalSuccessorFrontier.
Module RF:=IMPCNormalRetirementFrontier.IMPCNormalRetirementFrontier.
Module NL:=IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.
Theorem actual choices inputs initial before after records
 (old:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial(Prefix.samples inputs)before)
 (next:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial(Prefix.samples inputs)after):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(Prefix.samples inputs)before after ->
 is_zero(Store.acc 1297%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 1297%num(Debt.point_store choices after))=true ->
 is_zero(Store.acc 46584%num(Debt.point_store choices before))=true ->
 NT.step choices initial(Prefix.samples inputs)before after old next ->SF.carries choices initial(Prefix.samples inputs)before old ->
 SF.carries choices initial(Prefix.samples inputs)after next.
Proof.
 move=>Init Domain Run Link Core AfterCore NoRedirect Transition Old.
 pose joint:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ old.
 pose ledger:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.ledger _ _ _ _ old.
 pose advanced:=E.advance choices before after(K.expected _ _ _ _ _ joint)(K.last_retired _ _ _ _ _ joint).
 pose suffix:=drop(NL.retired_count choices before)(NT.cells _ _ _ _ old).
 have Prepared:SF.entry choices initial(Prefix.samples inputs)before advanced.1 advanced.2 suffix(NT.cursor _ _ _ _ old)(Gen.pending_causes ledger).
 { case Retire:(E.retire_owner choices before)=>[owner|].
   - have[receipt[Receipt Birth]]:=RF.actual_birth choices inputs initial before records old owner Run Retire NoRedirect.
     rewrite/advanced/E.advance AfterCore Retire Receipt /suffix/NL.retired_count Retire /SF.entry /=.
     split;first reflexivity. left. exact Birth.
   - rewrite/advanced/E.advance AfterCore Retire /suffix/NL.retired_count Retire drop0. exact Old. }
 have Reset:is_zero(Store.acc 1343%num(Debt.point_store choices before))=true.
 { rewrite(FetchResetAliases.FetchResetAliases.shared_reset(P.actual choices before)). exact Core. }
 have Flush:is_zero(Store.acc 47254%num(Debt.point_store choices before))=true.
 { have[_[FrontFlush _]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(P.actual choices before). by rewrite FrontFlush NoRedirect. }
 have Clear:=IMIdleWaitingCursor.IMIdleWaitingCursor.clear_cancel choices before Reset Flush.
 have Align:=NT.payload _ _ _ _ _ _ _ Transition.
 change(SF.entry choices initial(Prefix.samples inputs)after(NT.replay_pair _ _ _ _ next).1(NT.replay_pair _ _ _ _ next).2(NT.cells _ _ _ _ next)(NT.cursor _ _ _ _ next)(Gen.pending_causes(IMPCExecutionCoupledState.IMPCExecutionCoupledState.ledger _ _ _ _ next))).
 rewrite(NT.replay _ _ _ _ _ _ _ Transition).
 change(SF.entry choices initial(Prefix.samples inputs)after advanced.1 advanced.2(NT.cells _ _ _ _ next)(NT.cursor _ _ _ _ next)(Gen.pending_causes(IMPCExecutionCoupledState.IMPCExecutionCoupledState.ledger _ _ _ _ next))).
 case NoCapture:(is_zero(Store.acc 47215%num(Debt.point_store choices before))).
 - have Quiet:Gen.capturingb(Debt.point_store choices before)=false by rewrite/Gen.capturingb Reset Flush NoCapture.
   have Pending:Gen.pending_causes(IMPCExecutionCoupledState.IMPCExecutionCoupledState.ledger _ _ _ _ next)=Gen.pending_causes ledger.
   { rewrite(NT.ledger _ _ _ _ _ _ _ Transition). exact(Gen.quiet_pending _ _ _ Clear Quiet). }
   have NoCF:~F.capturing(Debt.point_store choices before).
   { move=>[_[_ Fire]]. by rewrite NoCapture in Fire. }
   have Safe:=Debt.safe_step choices initial(Prefix.samples inputs)before before after records(Debt.safe_here _ _ _ _)Run Link NoCF Clear.
   rewrite Pending(NT.cursor_quiet _ _ _ _ _ _ _ Transition NoCapture).
   rewrite/NL.logical NoCapture cats0 in Align.
   apply(SF.entry_payload _ _ _ _ _ _ _ _ _ _ Align).
   exact(SF.entry_quiet _ _ _ _ _ _ _ _ _ _ Prepared Safe).
 - have Capture:F.capturing(Debt.point_store choices before)by split;[exact Reset|split;[exact Flush|exact NoCapture]].
   have PC:=IMPCRealizedCursorCapture.IMPCRealizedCursorCapture.actual_pc choices(head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(Prefix.samples inputs))initial(Prefix.samples inputs)before records(K.cache _ _ _ _ _ joint)(K.relay _ _ _ _ _ joint)(K.physical_q _ _ _ _ _ joint)(K.physical_seed _ _ _ _ _ joint)(K.pending _ _ _ _ _ joint)(K.cursor _ _ _ _ _ joint)Init(D.im_domain _ _ _ Domain)Run(K.physical_history _ _ _ _ _ joint)(K.cursor_source _ _ _ _ _ joint)Capture.
   rewrite/NL.logical NoCapture in Align.
   apply(SF.entry_payload _ _ _ _ _ _ _ _ _ _ Align).
   exact(SF.entry_capture _ _ _ _ _ _ _ _ _ _ _ _ _ Prepared Run Capture PC).
Qed.
Print Assumptions actual.
End IMPCExecutionNormalFrontierStep.
