From NutProof Require IMCExceptionRouting.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportExecutionAncestor FetchRedirectCancellation FetchResetAliases IMCCaptureControlFacts IMCIdleWaitingCursor IMCNoExceptionExecutionDomain IMCPCActualNormalLiveStep IMCPCConcreteCausalLedger IMCPCExecutionCoupledState IMCPCExecutionNormalTransition IMCPCExpectedCursorLedger IMCPCGeneratedCausalLedger IMCPCJointSchema IMCPCNormalRetirementFrontier IMCPCNormalSuccessorFrontier IMCPCRealizedCursorCapture LoRunPrefixSamples LoadSynchronizedReceiptExecution MemoryQueueControlEdge.

From NutProof Require IMCExceptionPCSuccessorRetirement IMCExceptionExecutionFrame IMCExceptionNormalTransition IMCExceptionPCExecutionRetirementHead.
Module IMCExceptionNormalFrontier.
Definition carries choices initial whole current
 (a:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial whole current) :=
 IMCExceptionTrapFrontier.IMCExceptionTrapFrontier.carries_front choices initial whole current
  (IMCExceptionNormalTransition.IMCExceptionNormalTransition.replay_pair _ _ _ _ a).1
  (IMCExceptionNormalTransition.IMCExceptionNormalTransition.replay_pair _ _ _ _ a).2
  (IMCExceptionNormalTransition.IMCExceptionNormalTransition.cells _ _ _ _ a)
  (IMCExceptionNormalTransition.IMCExceptionNormalTransition.cursor _ _ _ _ a)
  (IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes (IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ a)).
Theorem actual_birth choices inputs initial before after records
 (old:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->
 is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 exists receipt,IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt /\
 IMCExceptionRouting.IMCExceptionRouting.certified choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before receipt
 (drop 1(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ old)))
 (IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor _ _ _ _ _(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ old)))
 (IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ old)).
Proof.
 move=>Init LocalStep Link Eval Run Retire NoRedirect.
 pose joint:=IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ old.
 have[parent[rest[receipt[Shape[Stage[Receipt[Source PC]]]]]]]:=IMCExceptionPCExecutionRetirementHead.IMCExceptionPCExecutionRetirementHead.actual_head choices inputs initial before records old owner Run Retire.
 exists receipt. split;first exact Receipt.
 exists parent. split.
 - split.
   + exists before,records,(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_entry _ _ _ _ _ joint),(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_last _ _ _ _ _ joint),(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_origins _ _ _ _ _ joint),(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_items _ _ _ _ _ joint),(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_sources _ _ _ _ _ joint),(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.owners _ _ _ _ _ joint),owner.
   exact(conj Run(conj(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.frontend_history _ _ _ _ _ joint)(conj Retire(conj NoRedirect(conj Receipt Source))))).
   + split.
     { move=>NoBru. exact(proj2(IMCPCReceiptCaptureSuccessor.IMCPCReceiptCaptureSuccessor.receipt_capture_nonbru
        _ _ _ _ _ _ _ _ _ _ owner receipt parent
        (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.frontend_history _ _ _ _ _ joint) Receipt Source PC NoBru)). }
     move=>producer first cursor0 debts0 Store Plan.
     exact(IMCExceptionPCSuccessorRetirement.IMCExceptionPCSuccessorRetirement.receipt_exit_path
       choices inputs initial before after records (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_entry _ _ _ _ _ joint) (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_last _ _ _ _ _ joint) (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_origins _ _ _ _ _ joint) (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_items _ _ _ _ _ joint) (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_sources _ _ _ _ _ joint) (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.owners _ _ _ _ _ joint)
       owner receipt parent producer first cursor0 debts0 Plan
       Init LocalStep Run (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.frontend_history _ _ _ _ _ joint)
       Link Eval Retire Receipt Source PC Store NoRedirect).
 - have Ledger:=IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.successors _ _ _ _ old.
   rewrite Shape /= drop0. rewrite Shape in Ledger.
   destruct rest as[|child tail];[exact Ledger|exact(proj1 Ledger)].
Qed.
Theorem actual choices inputs initial before after records
 (old:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)
 (next:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices after))=true ->
 is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 IMCExceptionNormalTransition.IMCExceptionNormalTransition.step choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after old next ->carries choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before old ->
 carries choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after next.
Proof.
 move=>Init LocalStep Run Link Eval Core AfterCore NoRedirect Transition Old.
 have Domain:=proj1 LocalStep.
 pose joint:=IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ old.
 pose ledger:=IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ old.
 pose advanced:=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired _ _ _ _ _ joint).
 pose suffix:=drop(IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.retired_count choices before)(IMCExceptionNormalTransition.IMCExceptionNormalTransition.cells _ _ _ _ old).
 have Prepared:IMCExceptionTrapFrontier.IMCExceptionTrapFrontier.carries_front choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before advanced.1 advanced.2 suffix(IMCExceptionNormalTransition.IMCExceptionNormalTransition.cursor _ _ _ _ old)(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes ledger).
 { case Retire:(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before)=>[owner|].
   - have[receipt[Receipt Birth]]:=actual_birth choices inputs initial before after records old owner Init LocalStep Link Eval Run Retire NoRedirect.
     rewrite/advanced/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance AfterCore Retire Receipt /suffix/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.retired_count Retire /=.
     left. split;first reflexivity. left. exact Birth.
   - rewrite/advanced/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance AfterCore Retire /suffix/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.retired_count Retire drop0. exact Old. }
 have Reset:is_zero(Store.acc 1343%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true.
 { rewrite(FetchResetAliases.FetchResetAliases.shared_reset(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)). exact Core. }
 have Flush:is_zero(Store.acc 47254%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true.
 { have[_[FrontFlush _]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before). by rewrite FrontFlush NoRedirect. }
 have Clear:=IMCIdleWaitingCursor.IMCIdleWaitingCursor.clear_cancel choices before Reset Flush.
 have Align:=IMCExceptionNormalTransition.IMCExceptionNormalTransition.payload _ _ _ _ _ _ _ Transition.
 change(IMCExceptionTrapFrontier.IMCExceptionTrapFrontier.carries_front choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after(IMCExceptionNormalTransition.IMCExceptionNormalTransition.replay_pair _ _ _ _ next).1(IMCExceptionNormalTransition.IMCExceptionNormalTransition.replay_pair _ _ _ _ next).2(IMCExceptionNormalTransition.IMCExceptionNormalTransition.cells _ _ _ _ next)(IMCExceptionNormalTransition.IMCExceptionNormalTransition.cursor _ _ _ _ next)(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ next))).
 rewrite(IMCExceptionNormalTransition.IMCExceptionNormalTransition.replay _ _ _ _ _ _ _ Transition).
 change(IMCExceptionTrapFrontier.IMCExceptionTrapFrontier.carries_front choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after advanced.1 advanced.2(IMCExceptionNormalTransition.IMCExceptionNormalTransition.cells _ _ _ _ next)(IMCExceptionNormalTransition.IMCExceptionNormalTransition.cursor _ _ _ _ next)(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ next))).
 case NoCapture:(is_zero(Store.acc 47215%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))).
 - have Quiet:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capturingb(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=false by rewrite/IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capturingb Reset Flush NoCapture.
   have Pending:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ next)=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes ledger.
   { rewrite(IMCExceptionNormalTransition.IMCExceptionNormalTransition.ledger _ _ _ _ _ _ _ Transition). exact(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.quiet_pending _ _ _ Clear Quiet). }
   have NoCF:~IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before).
   { move=>[_[_ Fire]]. by rewrite NoCapture in Fire. }
   have Safe:=IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_step choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before before after records(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_here _ _ _ _)Run Link NoCF Clear.
   rewrite Pending(IMCExceptionNormalTransition.IMCExceptionNormalTransition.cursor_quiet _ _ _ _ _ _ _ Transition NoCapture).
   rewrite/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.logical NoCapture cats0 in Align.
   apply(IMCExceptionTrapFrontier.IMCExceptionTrapFrontier.same_payload _ _ _ _ _ _ _ _ _ _ Align).
   exact(IMCExceptionTrapFrontier.IMCExceptionTrapFrontier.quiet_span _ _ _ _ _ _ _ _ _ _ Prepared Safe).
 - have Capture:IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)by split;[exact Reset|split;[exact Flush|exact NoCapture]].
   have PC:=IMCPCRealizedCursorCapture.IMCPCRealizedCursorCapture.actual_pc choices(head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cache _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.relay _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_q _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_seed _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.pending _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor _ _ _ _ _ joint)Init(Domain)Run(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_history _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor_source _ _ _ _ _ joint)Capture.
   rewrite/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.logical NoCapture in Align.
   apply(IMCExceptionTrapFrontier.IMCExceptionTrapFrontier.same_payload _ _ _ _ _ _ _ _ _ _ Align).
   exact(IMCExceptionTrapFrontier.IMCExceptionTrapFrontier.new_capture _ _ _ _ _ _ _ _ _ _ _ _ _ Prepared Run Capture PC).
Qed.
End IMCExceptionNormalFrontier.
