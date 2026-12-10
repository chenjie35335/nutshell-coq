From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMPCConcreteInitialization IMPCConcreteCausalLedger IMStartupResetExecutionDomain IMPCResetReleasePhysical IMPCExpectedCursorQuietStep ReferencePCExactNextPriority ActualReferenceReset IMPCJointInvariantDraft FetchResetAliases FetchPCResetStallStep IBFRedirectStateCancellation IMCFCaptureControlFacts IBF101ProtocolBindings DUTIBFStateBindings DUTIBFStateInitialization IMFetchRequestSourceList IMStrictLinkedCheckerWindow DUTDecoderFIFOIssueStep PipelineResetCoherence.
From NutProof Require IMPCExecutionCoupledState IMPCReceiptCausalProvenance IMPCGeneratedCausalLedger.
From NutProof Require IMPCNormalSuccessorFrontier.
Module IMPCNormalFrontierResetRelease.
Module SF:=IMPCNormalSuccessorFrontier.IMPCNormalSuccessorFrontier.
Module EC:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.
Module EP:=IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.
Module Gen:=IMPCGeneratedCausalLedger.IMPCGeneratedCausalLedger.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module K:=IMPCJointSchema.IMPCJointSchema.
Module Concrete:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module X:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Reset:=FetchResetAliases.FetchResetAliases.
Module B:=DUTIBFStateBindings.DUTIBFStateBindings.
Module I:=IBFRedirectStateCancellation.IBFRedirectStateCancellation.
Module CF:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module Pending:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module Tags:=FetchRequestTagHistory.FetchRequestTagHistory.
Module ListSource:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module Queue:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module L:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.
Module Front:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module Window:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module Physical:=IMPCResetReleasePhysical.IMPCResetReleasePhysical.
Module Quiet:=IMPCExpectedCursorQuietStep.IMPCExpectedCursorQuietStep.
Lemma before_retire_none choices(before:P.point choices):
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=false ->E.retire_owner choices before=None.
Proof.
 move=>Hot. have[_ Same]:=@PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(F.Cycle(P.cycle choices before))(P.previous choices before)(P.inputs choices before)(P.states choices before)(P.actual choices before).
 by rewrite/E.retire_owner Same Hot.
Qed.
Lemma expected_vector choices initial whole before after(joint:K.joint choices initial whole before(EP.instance choices initial whole before)):
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=false ->
 low 39(E.advance choices before after(K.expected _ _ _ _ _ joint)(K.last_retired _ _ _ _ _ joint)).1=low 39 E.reset_pc.
Proof.
 move=>Hot. have Empty:=before_retire_none choices before Hot.
 have Match:=K.expected_reference _ _ _ _ _ joint.
 unfold E.reference_match in Match.
 rewrite(ReferencePCExactNextPriority.ReferencePCExactNextPriority.actual_next_priority(P.actual choices before))(ActualReferenceReset.ActualReferenceReset.reference_reset_equal(P.actual choices before))Hot in Match.
 rewrite/E.advance Empty. case:(is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after))));cbn;last reflexivity.
 exact(Logic.eq_trans Match(Logic.eq_sym Quiet.reset_representation)).
Qed.
Theorem empty_joint choices reset_sample initial whole before after records
 (joint:K.joint choices initial whole before(EP.instance choices initial whole before)):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 S.execution choices initial whole before records ->P.link Q.LoadQueue choices initial whole before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=false ->exists result:K.joint choices initial whole after(EP.instance choices initial whole after),
 K.cells _ _ _ _ _ result=[::] /\ K.cursor _ _ _ _ _ result=J.AwaitInput E.reset_pc /\ K.cursor_causes _ _ _ _ _ result=[::] /\
 K.expected _ _ _ _ _ result=(E.advance choices before after(K.expected _ _ _ _ _ joint)(K.last_retired _ _ _ _ _ joint)).1 /\
 K.last_retired _ _ _ _ _ result=(E.advance choices before after(K.expected _ _ _ _ _ joint)(K.last_retired _ _ _ _ _ joint)).2.
Proof.
 move=>Init Domain Past Link Eval Hot.
 have[cache1[relay1[q1[PhysicalHistory Queued]]]]:=Physical.actual_history_empty choices reset_sample initial whole before after records(K.cache _ _ _ _ _ joint)(K.relay _ _ _ _ _ joint)(K.physical_q _ _ _ _ _ joint)(K.physical_seed _ _ _ _ _ joint)(K.pending _ _ _ _ _ joint)Init Domain Past Link(K.physical_history _ _ _ _ _ joint)Hot.
 have[last1[origins1[sources1[owners1[Frontend LiveEmpty]]]]]:=Physical.actual_frontend_empty choices initial whole before after(K.front_entry _ _ _ _ _ joint)(K.front_last _ _ _ _ _ joint)(K.front_origins _ _ _ _ _ joint)(K.front_items _ _ _ _ _ joint)(K.front_sources _ _ _ _ _ joint)(K.owners _ _ _ _ _ joint)(K.frontend_history _ _ _ _ _ joint)Link Eval Hot.
 have[Idle FetchPC]:=Physical.actual_physical_pc choices initial whole before after Link Hot.
 have Empty:=before_retire_none choices before Hot.
 have Match:E.reference_match choices after(E.advance choices before after(K.expected _ _ _ _ _ joint)(K.last_retired _ _ _ _ _ joint)).1.
 { case Clear:(is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))).
   - exact(Quiet.actual_bubble choices initial whole before after records _ _ Past Link Eval(K.expected_reference _ _ _ _ _ joint)Clear Empty).
   - exact(Quiet.actual_reset choices before after _ _ Clear). }
 have Tokens:T.ex_token(P.tokens choices after)=None /\T.wb_token(P.tokens choices after)=None.
 { destruct Link. cbn[P.point_of P.tokens P.actual]in Hot|-*. rewrite/T.advance_tokens Hot. split;reflexivity. }
 unshelve eexists. { refine {|K.expected:=(E.advance choices before after(K.expected _ _ _ _ _ joint)(K.last_retired _ _ _ _ _ joint)).1;
 K.last_retired:=(E.advance choices before after(K.expected _ _ _ _ _ joint)(K.last_retired _ _ _ _ _ joint)).2;
 K.actual_effect_replay:=E.next choices initial whole before after _ _ records(K.actual_effect_replay _ _ _ _ _ joint)Past Link Eval;
 K.expected_reference:=Match;
 K.cache:=cache1;K.relay:=relay1;K.physical_q:=q1;K.physical_seed:=K.physical_seed _ _ _ _ _ joint;K.pending:=None;K.physical_history:=PhysicalHistory;
 K.owners:=owners1;K.front_entry:=None;K.front_last:=last1;K.front_origins:=origins1;K.front_items:=[::];K.front_sources:=sources1;K.frontend_history:=Frontend;
 K.cells:=[::];K.cursor:=J.AwaitInput E.reset_pc;K.cursor_causes:=[::]|}.
 - exact(Logic.eq_sym LiveEmpty).
 - by move=>c Member;inversion Member.
 - constructor.
 - by move=>owner Slot;rewrite(proj2 Tokens)in Slot.
 - by move=>owner Slot;rewrite(proj1 Tokens)in Slot.
 - split;first exact Idle. rewrite Queued /=. exact(Logic.eq_sym FetchPC).
 - by move=>c Member;inversion Member.
 - by move=>cause Member;inversion Member.
 - move=>Clear. left. cbn[J.next_cf_pc]. rewrite(expected_vector choices initial whole before after joint Hot)(low_low _(leqnn 39)). reflexivity.
}
 repeat split;reflexivity.
Qed.

Theorem actual_release choices reset_sample initial whole before after records
 (state:EC.coupled choices initial whole before):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 S.execution choices initial whole before records ->P.link Q.LoadQueue choices initial whole before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=false ->
 K.last_retired _ _ _ _ _(EC.joint _ _ _ _ state)=None ->
 exists next:EC.coupled choices initial whole after,SF.carries choices initial whole after next.
Proof.
 move=>Init Domain Run Link Eval Hot LastNone.
 have[result[Cells[Cursor[Causes[Expected Last]]]]]:=empty_joint choices reset_sample initial whole before after records(EC.joint _ _ _ _ state)Init Domain Run Link Eval Hot.
 have Cancel:Pending.cancel(A.lane_store(P.actual choices before))=true.
 { rewrite/Pending.cancel(Reset.cache_reset_equal(P.actual choices before))Hot. reflexivity. }
 have Empty:Gen.pending_causes(Gen.advance(P.cycle choices before)(A.lane_store(P.actual choices before))(EC.ledger _ _ _ _ state))=[::].
 { by rewrite/Gen.advance Cancel. }
 unshelve eexists. { refine {|EC.ledger:=Gen.advance(P.cycle choices before)(A.lane_store(P.actual choices before))(EC.ledger _ _ _ _ state);
 EC.generated:=Gen.next choices initial whole before after(EC.ledger _ _ _ _ state)records(EC.generated _ _ _ _ state)Run Link Eval;
 EC.joint:=result|}.
 - rewrite Cursor. exact I.
 - move=>c Member. rewrite Cells in Member. contradiction.
 - by rewrite Causes Empty.
 - move=>cause Member. rewrite Empty in Member. contradiction.
 - rewrite/EC.physical_suffix Cells. exact I.
 - rewrite Cells. exact I.
}
 change(SF.entry choices initial whole after(K.expected _ _ _ _ _ result)(K.last_retired _ _ _ _ _ result)(K.cells _ _ _ _ _ result)(J.next_cf_pc(K.cursor _ _ _ _ _ result))(Gen.pending_causes(Gen.advance(P.cycle choices before)(A.lane_store(P.actual choices before))(EC.ledger _ _ _ _ state)))).
 have NoRetire:=before_retire_none choices before Hot.
 have NewLast:K.last_retired _ _ _ _ _ result=None.
 { rewrite Last/E.advance NoRetire. case:(is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))) ;[exact LastNone|reflexivity]. }
 rewrite/SF.entry NewLast Cells Cursor /= Expected(expected_vector choices initial whole before after(EC.joint _ _ _ _ state)Hot).
 by rewrite(low_low _(leqnn 39)).
Qed.
Print Assumptions actual_release.
End IMPCNormalFrontierResetRelease.
