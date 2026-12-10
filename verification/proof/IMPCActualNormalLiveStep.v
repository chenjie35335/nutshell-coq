From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorLedger IMFetchActivePendingHistory IMFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCFNoCaptureSpan IMWeakPCFrontier IMNoExceptionExecutionDomain.
From NutProof Require IMPCJointInvariantDraft.
From NutProof Require IMPCJointHeadInterface.
From NutProof Require IMPCJointInvariantV2 IMIdleOddAnchorSpan IMRedirectCursorStep IMPCJointSchema IMWait2RequestAnchorSpan IMExtraSixRequestFirstCF IMNoExceptionActualPoint IMIdleWaitingCursor.
From NutProof Require IMPCConcreteCausalLedger.
From NutProof Require IMPCGeneratedCausalLedger IMPCGeneratedRouteSound IMEffectiveSixWait2BirthSound.
From NutProof Require IMPCActualCausalRoutes.
From NutProof Require IMPCActualSuccessorLedger.
From NutProof Require IMPCActualPayloadTransport IMPCCompleteLiveSources IMPCMaterializedLiveOrder.
From NutProof Require FrontendLiveOriginConservation.
Module IMPCActualNormalLiveStep.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Import J.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module Reach:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module Width:=IMWeakPCFrontier.IMWeakPCFrontier.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module PH:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module O:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.

Module K:=IMPCJointSchema.IMPCJointSchema.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module Path:=IMWait2RequestAnchorSpan.IMWait2RequestAnchorSpan.
Module Cancel:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module Gen:=IMPCGeneratedCausalLedger.IMPCGeneratedCausalLedger.
Module Front:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module R:=IMPCActualCausalRoutes.IMPCActualCausalRoutes.
Module SL:=IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.
Definition origin(c:J.cell):PH.origin:=Some(J.capture_id c,J.capture_store c).
Module PT:=IMPCActualPayloadTransport.IMPCActualPayloadTransport.
Module Complete:=IMPCCompleteLiveSources.IMPCCompleteLiveSources.
Module Live:=FrontendLiveOriginConservation.FrontendLiveOriginConservation.
Definition retired_count choices(before:P.point choices):=match E.retire_owner choices before with None=>0|Some _=>1 end.
Definition logical choices(before:P.point choices)(cells:seq J.cell)(debts:seq J.raw_cause):=
 drop(retired_count choices before)cells++
 if is_zero(Store.acc 47215%num(Debt.point_store choices before))then[::]
 else[::J.CFCell(P.cycle choices before)(Debt.point_store choices before)J.Buffered debts].
Theorem actual_projection choices initial whole before after records entry last origins items sources owners cells debts:
 S.execution choices initial whole before records ->G.flow choices initial whole before entry last origins items sources owners ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 2%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 46584%num(Debt.point_store choices before))=true ->
 map origin cells=J.live_origins choices before entry items sources owners ->
 map origin(logical choices before cells debts)=Live.next_live choices before after entry origins sources owners.
Proof.
 move=>Run Flow Link Eval Core Top Redirect Projection.
 rewrite(Live.actual_retirement_step choices initial whole before after records entry last origins items sources owners Run Flow Link Eval Core Top Redirect).
 rewrite/logical map_cat map_drop Projection/retired_count/Live.fresh/Debt.point_store.
 case:(is_zero(Store.acc 47215%num(A.lane_store(P.actual choices before))));reflexivity.
Qed.
Lemma drop_member A n(xs:seq A)c:List.In c(drop n xs) ->List.In c xs.
Proof. elim:n xs=>[|n IH][|x xs] /=;try tauto. move=>Member. right. exact(IH xs Member). Qed.
Theorem actual_labels choices before cells ledger:
 (forall c,List.In c cells ->Nat.lt(J.capture_id c)(P.cycle choices before)) ->
 (forall c,List.In c cells ->J.cell_causes c=Gen.capture_causes ledger(J.capture_id c)) ->
 Cancel.cancel(Debt.point_store choices before)=false ->
 is_zero(Store.acc 1343%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 47254%num(Debt.point_store choices before))=true ->
 forall c,List.In c(logical choices before cells(Gen.pending_causes ledger)) ->
 J.cell_causes c=Gen.capture_causes(Gen.advance(P.cycle choices before)(Debt.point_store choices before)ledger)(J.capture_id c).
Proof.
 move=>Age Labels Clear Reset Flush c Member.
 apply List.in_app_or in Member as[Old|Fresh].
 - have InOld:=drop_member _ (retired_count choices before)cells c Old.
   have Different:Nat.eqb(J.capture_id c)(P.cycle choices before)=false.
   { apply Nat.eqb_neq. exact(Nat.lt_neq _ _(Age c InOld)). }
   rewrite(Gen.old_index _ _ _ _ Different). exact(Labels c InOld).
 - case Valid:(is_zero(Store.acc 47215%num(Debt.point_store choices before)))in Fresh;first contradiction.
   destruct Fresh as[Same|Empty];last contradiction. subst c.
   cbn[J.cell_causes J.capture_id]. rewrite/Gen.advance Clear/Gen.capturingb Reset Flush Valid /= Nat.eqb_refl. reflexivity.
Qed.
Print Assumptions actual_projection.
Print Assumptions actual_labels.
End IMPCActualNormalLiveStep.
