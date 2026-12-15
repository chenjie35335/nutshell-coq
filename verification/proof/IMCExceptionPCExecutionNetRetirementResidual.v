From NutProof Require IMCExceptionCursorLedger IMCExceptionExecutionFrame IMCExceptionExpectedHead IMCExceptionJointTrapStep IMCExceptionOrdinaryLink IMCExceptionPCPlainCursorRetirement.
From NutProof Require FrontendIMCLegalInstructionDomain.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXMemoryReportExecutionAncestor EXWBCheckerTokenStep IMCPCActualCausalRoutes IMCPCActualSuccessorLedger IMCPCExecutionCoupledState IMCPCExpectedCursorLedger IMCPCGeneratedCausalLedger IMCPCJointInvariantDraft IMCPCJointSchema IMCPCReceiptCausalProvenance IMCPCPlainCursorNoCapture LoRunPrefixSamples LoadSynchronizedReceiptExecution MemoryQueueControlEdge RFPhaseCorrespondence.

Module IMCExceptionPCExecutionNetRetirementResidual.
Definition advance choices initial whole before after
 (old:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial whole before):=
 let joint:=IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ old in
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired _ _ _ _ _ joint).
Definition remaining choices initial whole before
 (old:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial whole before):=
 drop 1(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ (IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ old)).
Definition cursor choices initial whole before
 (old:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial whole before):=
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor _ _ _ _ _ (IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ old)).
Definition debts choices initial whole before
 (old:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial whole before):=
 IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ old).
(* A semantic residual over the two actual execution points. No synthetic
   physical point is inserted between retirement and a simultaneous capture. *)
Record residual choices initial whole before after
 (old:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial whole before):Type:={
 replay_after:IMCExceptionCursorLedger.IMCExceptionCursorLedger.history choices initial whole after(advance _ _ _ _ after old).1(advance _ _ _ _ after old).2;
 reference_after:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match choices after(advance _ _ _ _ after old).1;
 removed_chain:IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole before)
 (advance _ _ _ _ after old).1(remaining _ _ _ _ old)(cursor _ _ _ _ old)(debts _ _ _ _ old);
 rest_suffix:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.physical_suffix choices initial whole before
 (remaining _ _ _ _ old)(cursor _ _ _ _ old)(debts _ _ _ _ old);
 rest_successors:IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain choices initial whole before
 (remaining _ _ _ _ old)(cursor _ _ _ _ old)(debts _ _ _ _ old)
}.
Theorem actual choices inputs initial before after records
 (old:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)owner receipt:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->
 is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->
 (forall c rest owner,IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ (IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ old)=c::rest ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner c=Some owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ (IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ old))) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 inhabited(residual choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after old).
Proof.
 move=>Init Domain Run Link Evaluate AfterCore NoRedirect Retire Receipt Good Bank.
 pose joint:=IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ old.
 pose ledger:=IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ old.
 have WB:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner.
 { unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner in Retire. case Reset:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in Retire;last discriminate Retire. exact Retire. }
 have[retired[rest[Shape[Stage OwnerPC]]]]:=IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.writeback_source _ _ _ _ _ joint owner WB.
 have Member:List.In retired(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ joint)by rewrite Shape;left.
 have[_[_[_[Binding _]]]]:=IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.live_sources _ _ _ _ _ joint retired Member.
 have Source:IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.owners _ _ _ _ _ joint owner=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id retired,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store retired).
 { apply(Binding owner). by rewrite/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner Stage. }
 have Advance:advance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after old=(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt,Some receipt).
 { by rewrite/advance/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance AfterCore Retire Receipt. }
 have Replay:=IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.regular choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after _ _ records(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.actual_effect_replay _ _ _ _ _ joint)Run Link Evaluate (proj1 (proj2 Domain)).
 have Reference:=IMCExceptionExpectedHead.IMCExceptionExpectedHead.next choices inputs initial before after records old Init Domain Run Link Evaluate AfterCore Good Bank.
 have Suffix:=IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.suffix _ _ _ _ old.
 change(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.physical_suffix choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ joint)(cursor _ _ _ _ old)(debts _ _ _ _ old))in Suffix.
 rewrite/IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.physical_suffix Shape in Suffix.
 have Ledger:=IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.successors _ _ _ _ old.
 change(IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ joint)(cursor _ _ _ _ old)(debts _ _ _ _ old))in Ledger.
 rewrite Shape in Ledger.
 have Physical:IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc retired)(retired::rest)(cursor _ _ _ _ old)(debts _ _ _ _ old).
 { split;last exact Suffix. left. by rewrite/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc(low_low _(leqnn 39)). }
 have Removed:=IMCExceptionPCPlainCursorRetirement.IMCExceptionPCPlainCursorRetirement.actual_remove_here choices inputs initial before after records _ _ _ _ _ _ (IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc retired)retired rest _ _ owner receipt _ _ _ _ _ (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor _ _ _ _ _ joint)
 Init Domain Run(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.frontend_history _ _ _ _ _ joint)Link Evaluate Retire Receipt Source OwnerPC NoRedirect Physical Ledger(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_history _ _ _ _ _ joint)(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.cursor_plain _ _ _ _ old)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor_source _ _ _ _ _ joint)(IMCPCPlainCursorNoCapture.IMCPCPlainCursorNoCapture.low_next_cf _).
 have Remaining:remaining choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before old=rest.
 { exact(Logic.eq_trans(f_equal(fun cells=>drop 1 cells)Shape)(drop0 rest)). }
 constructor. refine {|replay_after:=Replay;reference_after:=Reference|}.
 - rewrite Advance Remaining /=. exact Removed.
 - rewrite Remaining. destruct rest as[|child tail];first exact I. exact(proj2 Suffix).
 - rewrite Remaining. exact(IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.remove_head _ _ _ _ _ _ _ _ Ledger).
Qed.
End IMCExceptionPCExecutionNetRetirementResidual.
