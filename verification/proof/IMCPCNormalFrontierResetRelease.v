From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMCPCConcreteInitialization IMCPCConcreteCausalLedger IMStartupResetExecutionDomain IMCPCResetReleasePhysical IMCPCExpectedCursorQuietStep ReferencePCExactNextPriority ActualReferenceReset IMCPCJointInvariantDraft FetchResetAliases FetchPCResetStallStep IBFRedirectStateCancellation IMCCaptureControlFacts IBF101ProtocolBindings DUTIBFStateBindings DUTIBFStateInitialization IMCFetchRequestSourceList IMStrictLinkedCheckerWindow DUTDecoderFIFOIssueStep PipelineResetCoherence.
From NutProof Require IMCPCExecutionCoupledState IMCPCReceiptCausalProvenance IMCPCGeneratedCausalLedger.
From NutProof Require IMCPCNormalSuccessorFrontier.
Module IMCPCNormalFrontierResetRelease.

































Lemma before_retire_none choices(before:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=None.
Proof.
 move=>Hot. have[_ Same]:=@PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before).
 by rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner Same Hot.
Qed.
Lemma expected_vector choices initial whole before after(joint:IMCPCJointSchema.IMCPCJointSchema.joint choices initial whole before(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole before)):
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false ->
 low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ joint)).1=low 39 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reset_pc.
Proof.
 move=>Hot. have Empty:=before_retire_none choices before Hot.
 have Match:=IMCPCJointSchema.IMCPCJointSchema.expected_reference _ _ _ _ _ joint.
 unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match in Match.
 rewrite(ReferencePCExactNextPriority.ReferencePCExactNextPriority.actual_next_priority(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(ActualReferenceReset.ActualReferenceReset.reference_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))Hot in Match.
 rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance Empty. case:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))));cbn;last reflexivity.
 exact(Logic.eq_trans Match(Logic.eq_sym IMCPCExpectedCursorQuietStep.IMCPCExpectedCursorQuietStep.reset_representation)).
Qed.
Theorem empty_joint choices reset_sample initial whole before after records
 (joint:IMCPCJointSchema.IMCPCJointSchema.joint choices initial whole before(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole before)):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false ->exists result:IMCPCJointSchema.IMCPCJointSchema.joint choices initial whole after(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole after),
 IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ result=[::] /\ IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _ result=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reset_pc /\ IMCPCJointSchema.IMCPCJointSchema.cursor_causes _ _ _ _ _ result=[::] /\
 IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ result=(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ joint)).1 /\
 IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ result=(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ joint)).2.
Proof.
 move=>Init Domain Past Link Eval Hot.
 have[cache1[relay1[q1[PhysicalHistory Queued]]]]:=IMCPCResetReleasePhysical.IMCPCResetReleasePhysical.actual_history_empty choices reset_sample initial whole before after records(IMCPCJointSchema.IMCPCJointSchema.cache _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.relay _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.physical_q _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.physical_seed _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.pending _ _ _ _ _ joint)Init Domain Past Link(IMCPCJointSchema.IMCPCJointSchema.physical_history _ _ _ _ _ joint)Hot.
 have[last1[origins1[sources1[owners1[Frontend LiveEmpty]]]]]:=IMCPCResetReleasePhysical.IMCPCResetReleasePhysical.actual_frontend_empty choices initial whole before after(IMCPCJointSchema.IMCPCJointSchema.front_entry _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.front_last _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.front_origins _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.front_items _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.front_sources _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.owners _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.frontend_history _ _ _ _ _ joint)Link Eval Hot.
 have[Idle FetchPC]:=IMCPCResetReleasePhysical.IMCPCResetReleasePhysical.actual_physical_pc choices initial whole before after Link Hot.
 have Empty:=before_retire_none choices before Hot.
 have Match:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match choices after(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ joint)).1.
 { case Clear:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))).
   - exact(IMCPCExpectedCursorQuietStep.IMCPCExpectedCursorQuietStep.actual_bubble choices initial whole before after records _ _ Past Link Eval(IMCPCJointSchema.IMCPCJointSchema.expected_reference _ _ _ _ _ joint)Clear Empty).
   - exact(IMCPCExpectedCursorQuietStep.IMCPCExpectedCursorQuietStep.actual_reset choices before after _ _ Clear). }
 have Tokens:EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=None /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=None.
 { destruct Link. cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in Hot|-*. rewrite/EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens Hot. split;reflexivity. }
 unshelve eexists. { refine {|IMCPCJointSchema.IMCPCJointSchema.expected:=(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ joint)).1;
 IMCPCJointSchema.IMCPCJointSchema.last_retired:=(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ joint)).2;
 IMCPCJointSchema.IMCPCJointSchema.actual_effect_replay:=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.next choices initial whole before after _ _ records(IMCPCJointSchema.IMCPCJointSchema.actual_effect_replay _ _ _ _ _ joint)Past Link Eval;
 IMCPCJointSchema.IMCPCJointSchema.expected_reference:=Match;
 IMCPCJointSchema.IMCPCJointSchema.cache:=cache1;IMCPCJointSchema.IMCPCJointSchema.relay:=relay1;IMCPCJointSchema.IMCPCJointSchema.physical_q:=q1;IMCPCJointSchema.IMCPCJointSchema.physical_seed:=IMCPCJointSchema.IMCPCJointSchema.physical_seed _ _ _ _ _ joint;IMCPCJointSchema.IMCPCJointSchema.pending:=None;IMCPCJointSchema.IMCPCJointSchema.physical_history:=PhysicalHistory;
 IMCPCJointSchema.IMCPCJointSchema.owners:=owners1;IMCPCJointSchema.IMCPCJointSchema.front_entry:=None;IMCPCJointSchema.IMCPCJointSchema.front_last:=last1;IMCPCJointSchema.IMCPCJointSchema.front_origins:=origins1;IMCPCJointSchema.IMCPCJointSchema.front_items:=[::];IMCPCJointSchema.IMCPCJointSchema.front_sources:=sources1;IMCPCJointSchema.IMCPCJointSchema.frontend_history:=Frontend;
 IMCPCJointSchema.IMCPCJointSchema.cells:=[::];IMCPCJointSchema.IMCPCJointSchema.cursor:=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reset_pc;IMCPCJointSchema.IMCPCJointSchema.cursor_causes:=[::]|}.
 - exact(Logic.eq_sym LiveEmpty).
 - by move=>c Member;inversion Member.
 - constructor.
 - by move=>owner Slot;rewrite(proj2 Tokens)in Slot.
 - by move=>owner Slot;rewrite(proj1 Tokens)in Slot.
 - split;first exact Idle. rewrite Queued /=. exact(Logic.eq_sym FetchPC).
 - by move=>c Member;inversion Member.
 - by move=>cause Member;inversion Member.
 - move=>Clear. left. cbn[IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc]. rewrite(expected_vector choices initial whole before after joint Hot)(low_low _(leqnn 39)). reflexivity.
}
 repeat split;reflexivity.
Qed.

Theorem actual_release choices reset_sample initial whole before after records
 (state:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial whole before):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false ->
 IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state)=None ->
 exists next:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial whole after,IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.carries choices initial whole after next.
Proof.
 move=>Init Domain Run Link Eval Hot LastNone.
 have[result[Cells[Cursor[Causes[Expected Last]]]]]:=empty_joint choices reset_sample initial whole before after records(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state)Init Domain Run Link Eval Hot.
 have Cancel:IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=true.
 { rewrite/IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(FetchResetAliases.FetchResetAliases.cache_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))Hot. reflexivity. }
 have Empty:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.ledger _ _ _ _ state))=[::].
 { by rewrite/IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance Cancel. }
 unshelve eexists. { refine {|IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.ledger:=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.ledger _ _ _ _ state);
 IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.generated:=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.next choices initial whole before after(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.ledger _ _ _ _ state)records(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.generated _ _ _ _ state)Run Link Eval;
 IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint:=result|}.
 - rewrite Cursor. exact I.
 - move=>c Member. rewrite Cells in Member. contradiction.
 - by rewrite Causes Empty.
 - move=>cause Member. rewrite Empty in Member. contradiction.
 - rewrite/IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.physical_suffix Cells. exact I.
 - rewrite Cells. exact I.
}
 change(IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.entry choices initial whole after(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ result)(IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ result)(IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ result)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _ result))(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.ledger _ _ _ _ state)))).
 have NoRetire:=before_retire_none choices before Hot.
 have NewLast:IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ result=None.
 { rewrite Last/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance NoRetire. case:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))) ;[exact LastNone|reflexivity]. }
 rewrite/IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.entry NewLast Cells Cursor /= Expected(expected_vector choices initial whole before after(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state)Hot).
 by rewrite(low_low _(leqnn 39)).
Qed.
End IMCPCNormalFrontierResetRelease.
