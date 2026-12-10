From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExecutionCoupledState IMPCPlainCursorRetirement IMPCNetExpectedCursorStep IMPCSchemaHeadView.
Module IMPCExecutionNetRetirementResidual.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module K:=IMPCJointSchema.IMPCJointSchema.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module Eval:=LoFormalCircuit.LoFormalCircuit.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Definition advance choices initial whole before after
 (old:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial whole before):=
 let joint:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ old in
 E.advance choices before after(K.expected _ _ _ _ _ joint)(K.last_retired _ _ _ _ _ joint).
Definition remaining choices initial whole before
 (old:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial whole before):=
 drop 1(K.cells _ _ _ _ _ (IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ old)).
Definition cursor choices initial whole before
 (old:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial whole before):=
 J.next_cf_pc(K.cursor _ _ _ _ _ (IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ old)).
Definition debts choices initial whole before
 (old:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial whole before):=
 IMPCGeneratedCausalLedger.IMPCGeneratedCausalLedger.pending_causes(IMPCExecutionCoupledState.IMPCExecutionCoupledState.ledger _ _ _ _ old).
(* A semantic residual over the two actual execution points. No synthetic
   physical point is inserted between retirement and a simultaneous capture. *)
Record residual choices initial whole before after
 (old:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial whole before):Type:={
 replay_after:E.replay choices initial whole after(advance _ _ _ _ after old).1(advance _ _ _ _ after old).2;
 reference_after:E.reference_match choices after(advance _ _ _ _ after old).1;
 removed_chain:K.cells_from(IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.instance choices initial whole before)
 (advance _ _ _ _ after old).1(remaining _ _ _ _ old)(cursor _ _ _ _ old)(debts _ _ _ _ old);
 rest_suffix:IMPCExecutionCoupledState.IMPCExecutionCoupledState.physical_suffix choices initial whole before
 (remaining _ _ _ _ old)(cursor _ _ _ _ old)(debts _ _ _ _ old);
 rest_successors:IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.chain choices initial whole before
 (remaining _ _ _ _ old)(cursor _ _ _ _ old)(debts _ _ _ _ old)
}.
Theorem actual choices inputs initial before after records
 (old:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial(Prefix.samples inputs)before)owner receipt:
 Eval.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 Eval.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 is_zero(Store.acc 46584%num(A.lane_store(P.actual choices before)))=true ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 (forall c rest owner,K.cells _ _ _ _ _ (IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ old)=c::rest ->J.cell_owner c=Some owner ->J.wb_observed choices initial(Prefix.samples inputs)before owner ->J.cell_pc c=low 39(K.expected _ _ _ _ _ (IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ old))) ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->RF.state_relation(V.view_state(P.actual choices before))) ->
 inhabited(residual choices initial(Prefix.samples inputs)before after old).
Proof.
 move=>Init Domain Run Link Evaluate AfterCore NoRedirect Retire Receipt Good Bank.
 pose joint:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ old.
 pose ledger:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.ledger _ _ _ _ old.
 have WB:T.wb_token(P.tokens choices before)=Some owner.
 { unfold E.retire_owner in Retire. case Reset:(is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before))))in Retire;last discriminate Retire. exact Retire. }
 have[retired[rest[Shape[Stage OwnerPC]]]]:=K.writeback_source _ _ _ _ _ joint owner WB.
 have Member:List.In retired(K.cells _ _ _ _ _ joint)by rewrite Shape;left.
 have[_[_[_[Binding _]]]]:=K.live_sources _ _ _ _ _ joint retired Member.
 have Source:K.owners _ _ _ _ _ joint owner=Some(J.capture_id retired,J.capture_store retired).
 { apply(Binding owner). by rewrite/J.cell_owner Stage. }
 have Advance:advance choices initial(Prefix.samples inputs)before after old=(E.retired_successor receipt,Some receipt).
 { by rewrite/advance/E.advance AfterCore Retire Receipt. }
 have Replay:=E.next choices initial(Prefix.samples inputs)before after _ _ records(K.actual_effect_replay _ _ _ _ _ joint)Run Link Evaluate.
 have Reference:=IMPCNetExpectedCursorStep.IMPCNetExpectedCursorStep.actual_from_observed_head choices inputs initial before after records(IMPCSchemaHeadView.IMPCSchemaHeadView.view_of _ _ _ _ _ joint)Init Domain Run Link Evaluate Good Bank.
 have Suffix:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.suffix _ _ _ _ old.
 change(IMPCExecutionCoupledState.IMPCExecutionCoupledState.physical_suffix choices initial(Prefix.samples inputs)before(K.cells _ _ _ _ _ joint)(cursor _ _ _ _ old)(debts _ _ _ _ old))in Suffix.
 rewrite/IMPCExecutionCoupledState.IMPCExecutionCoupledState.physical_suffix Shape in Suffix.
 have Ledger:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.successors _ _ _ _ old.
 change(IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.chain choices initial(Prefix.samples inputs)before(K.cells _ _ _ _ _ joint)(cursor _ _ _ _ old)(debts _ _ _ _ old))in Ledger.
 rewrite Shape in Ledger.
 have Physical:K.cells_from(IMPCActualCausalRoutes.IMPCActualCausalRoutes.instance choices initial(Prefix.samples inputs)before)(J.cell_pc retired)(retired::rest)(cursor _ _ _ _ old)(debts _ _ _ _ old).
 { split;last exact Suffix. left. by rewrite/J.cell_pc(low_low _(leqnn 39)). }
 have Removed:=IMPCPlainCursorRetirement.IMPCPlainCursorRetirement.actual_remove_here choices inputs initial before after records _ _ _ _ _ _ (J.cell_pc retired)retired rest _ _ owner receipt _ _ _ _ _ (K.cursor _ _ _ _ _ joint)
 Init Domain Run(K.frontend_history _ _ _ _ _ joint)Link Evaluate Retire Receipt Source OwnerPC NoRedirect Physical Ledger(K.physical_history _ _ _ _ _ joint)(IMPCExecutionCoupledState.IMPCExecutionCoupledState.cursor_plain _ _ _ _ old)(K.cursor_source _ _ _ _ _ joint)(IMPCStrongNoCaptureStep.IMPCStrongNoCaptureStep.low_next_cf _).
 have Remaining:remaining choices initial(Prefix.samples inputs)before old=rest.
 { exact(Logic.eq_trans(f_equal(fun cells=>drop 1 cells)Shape)(drop0 rest)). }
 constructor. refine {|replay_after:=Replay;reference_after:=Reference|}.
 - rewrite Advance Remaining /=. exact Removed.
 - rewrite Remaining. destruct rest as[|child tail];first exact I. exact(proj2 Suffix).
 - rewrite Remaining. exact(IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.remove_head _ _ _ _ _ _ _ _ Ledger).
Qed.
End IMPCExecutionNetRetirementResidual.
