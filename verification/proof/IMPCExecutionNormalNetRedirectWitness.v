From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMPCConcreteCausalLedger IMPCJointSchema IMPCExpectedCursorLedger IMNoExceptionExecutionDomain IMPCJointInvariantDraft.
From NutProof Require IMPCSchemaHeadView IMPCHeadActualOwnerPC IMRedirectActualReceipt IMRedirectReceiptSuccessor IMRedirectCursorStep IMRedirectLiveStep.
From NutProof Require IMPCExecutionCoupledState IMPCReceiptLedgerLift.
From NutProof Require IMRedirectEvenReceipt.
From NutProof Require IMPCExecutionNormalRedirectWitness.
Module IMPCExecutionNormalNetRedirectWitness.
Module Base:=IMPCExecutionNormalRedirectWitness.IMPCExecutionNormalRedirectWitness.
Module Routes:=IMPCActualCausalRoutes.IMPCActualCausalRoutes.
Module EC:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.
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
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Theorem actual_step_witness choices inputs initial before after records
 (state:EC.coupled choices initial(Prefix.samples inputs)before):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 is_zero(Store.acc 46594%num(A.lane_store(P.actual choices before)))=true ->
 Store.acc 46584%num(A.lane_store(P.actual choices before))=[::true] ->
 (forall c rest owner,K.cells _ _ _ _ _(EC.joint _ _ _ _ state)=c::rest ->J.cell_owner c=Some owner ->J.wb_observed choices initial(Prefix.samples inputs)before owner ->J.cell_pc c=low 39(K.expected _ _ _ _ _(EC.joint _ _ _ _ state))) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state(P.actual choices before)) ->
 exists result:EC.coupled choices initial (Prefix.samples inputs) after,
 K.cells _ _ _ _ _(EC.joint _ _ _ _ result)=[::] /\
 J.next_cf_pc(K.cursor _ _ _ _ _(EC.joint _ _ _ _ result))=low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))) /\
 (K.expected _ _ _ _ _(EC.joint _ _ _ _ result),K.last_retired _ _ _ _ _(EC.joint _ _ _ _ result))=E.advance choices before after(K.expected _ _ _ _ _(EC.joint _ _ _ _ state))(K.last_retired _ _ _ _ _(EC.joint _ _ _ _ state)) /\
 EC.ledger _ _ _ _ result=Gen.advance(P.cycle choices before)(Concrete.point_store choices before)(EC.ledger _ _ _ _ state).

Proof.
 move=>Init Domain Past Link Eval Clear AfterClear FetchClear Redirect Good Bank.
 have[owner[receipt[Retire[Receipt More]]]]:=IMRedirectActualReceipt.IMRedirectActualReceipt.actual_receipt choices inputs initial before records Past Clear Redirect.
 have WB:T.wb_token(P.tokens choices before)=Some owner.
 { unfold E.retire_owner in Retire. case Reset:(is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before))))in Retire;last discriminate Retire. exact Retire. }
 have[c[rest[Cells0[Stage PC]]]]:=K.writeback_source _ _ _ _ _(EC.joint _ _ _ _ state)owner WB.
 have Owner:J.cell_owner c=Some owner by rewrite/J.cell_owner Stage.
 have Observed:=IMPCHeadActualOwnerPC.IMPCHeadActualOwnerPC.actual_observation choices initial(Prefix.samples inputs)before after records owner Past Link Eval Clear AfterClear WB.
 have OwnerPC:=Logic.eq_trans PC(Good c rest owner Cells0 Owner Observed).
 have EvenReceipt:forall other receipt0,E.retire_owner choices before=Some other ->E.actual_receipt choices before other=Some receipt0 ->lsb(low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))))=false ->E.retired_successor receipt0=low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))).
 { move=>other receipt0 Retire0 Receipt0 Even. exact(IMRedirectEvenReceipt.IMRedirectEvenReceipt.actual_even choices inputs initial before records other receipt0 Init Domain Past Retire0 Receipt0 Redirect Even). }
 have[next[Cells[Pending[Plain[NextPC Advance]]]]]:=Base.actual_joint_with_even_receipt choices inputs initial before after records
 (IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.instance choices initial(Prefix.samples inputs)before)(EC.joint _ _ _ _ state)
 Init Domain Past Link Eval Clear AfterClear FetchClear Redirect OwnerPC Bank EvenReceipt.
 have Canceled:IMFetchActivePendingStep.IMFetchActivePendingStep.cancel(Concrete.point_store choices before)=true by rewrite/IMFetchActivePendingStep.IMFetchActivePendingStep.cancel/Concrete.point_store Redirect /= orbT.
 exact(Base.assemble_witness choices initial(Prefix.samples inputs)before after records state next Past Link Eval Canceled Cells Pending Plain NextPC Advance).
Qed.
Theorem actual_step choices inputs initial before after records
 (state:EC.coupled choices initial(Prefix.samples inputs)before):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 is_zero(Store.acc 46594%num(A.lane_store(P.actual choices before)))=true ->
 Store.acc 46584%num(A.lane_store(P.actual choices before))=[::true] ->
 (forall c rest owner,K.cells _ _ _ _ _(EC.joint _ _ _ _ state)=c::rest ->J.cell_owner c=Some owner ->J.wb_observed choices initial(Prefix.samples inputs)before owner ->J.cell_pc c=low 39(K.expected _ _ _ _ _(EC.joint _ _ _ _ state))) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state(P.actual choices before)) ->
 inhabited(EC.coupled choices initial(Prefix.samples inputs)after).
Proof.
 move=>Init Domain Past Link Eval Clear AfterClear FetchClear Redirect Good Bank.
 have[next _]:=actual_step_witness choices inputs initial before after records state Init Domain Past Link Eval Clear AfterClear FetchClear Redirect Good Bank.
 exact(inhabits next).
Qed.
Print Assumptions actual_step_witness.
End IMPCExecutionNormalNetRedirectWitness.
