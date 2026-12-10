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
Module IMPCActualLiveMaterialization.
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
Definition decorate(index:nat->seq J.raw_cause)(c:J.cell):=J.CFCell(J.capture_id c)(J.capture_store c)(J.cell_stage c)(index(J.capture_id c)).
Lemma projected index cells:map origin(map(decorate index)cells)=map origin cells.
Proof. rewrite -map_comp. apply eq_map. by move=>c. Qed.
Lemma labels index cells:forall c,List.In c(map(decorate index)cells) ->J.cell_causes c=index(J.capture_id c).
Proof. move=>c Member. apply List.in_map_iff in Member as[old[Same Member]]. subst c. reflexivity. Qed.
Lemma aligned_sources choices initial whole left right:
 List.Forall2 PT.same_payload left right ->
 (forall c,List.In c left ->forall cause,List.In cause(J.cell_causes c) ->J.raw_sources choices initial whole cause) ->
 forall c,List.In c right ->forall cause,List.In cause(J.cell_causes c) ->J.raw_sources choices initial whole cause.
Proof.
 move=>Align. induction Align as[|a b xs ys Same Align IH];first by move=>_ c.
 move=>Sources c[At|InTail]cause Member.
 - subst c. have Causes:=congr1 snd Same. change(J.cell_causes a=J.cell_causes b)in Causes.
   apply(Sources a(or_introl Logic.eq_refl)cause). by rewrite Causes.
 - exact(IH(fun c InOld=>Sources c(or_intror InOld))c InTail cause Member).
Qed.
Theorem actual_cells choices initial whole current entry last origins items sources owners index logical:
 G.flow choices initial whole current entry last origins items sources owners ->
 map origin logical=J.live_origins choices current entry items sources owners ->
 (forall c,List.In c logical ->J.cell_causes c=index(J.capture_id c)) ->
 (forall c,List.In c logical ->forall cause,List.In cause(J.cell_causes c) ->J.raw_sources choices initial whole cause) ->
 exists cells,
 map origin cells=J.live_origins choices current entry items sources owners /\
 (forall c,List.In c cells ->J.source_binding choices initial whole current owners c) /\
 StronglySorted(fun a b=>Nat.lt(J.capture_id a)(J.capture_id b))cells /\
 J.wb_binding choices current cells /\J.ex_binding choices current cells /\
 (forall c,List.In c cells ->J.cell_causes c=index(J.capture_id c)) /\
 List.Forall2 PT.same_payload logical cells.
Proof.
 move=>Flow Logical Labels Sources.
 have[bare[Projection[Bindings[WB EX]]]]:=Complete.actual_current choices initial whole current entry last origins items sources owners Flow.
 set cells:=map(decorate index)bare.
 have Projected:map origin cells=J.live_origins choices current entry items sources owners.
 { rewrite/cells projected. exact Projection. }
 have Align:List.Forall2 PT.same_payload logical cells.
 { apply(PT.from_origins index logical cells);[by rewrite Logical Projected|exact Labels|exact(labels index bare)]. }
 have ActualSources:=aligned_sources choices initial whole logical cells Align Sources.
 exists cells. split;first exact Projected. split.
 - move=>c Member. have InCells:=Member. apply List.in_map_iff in Member as[old[Same Member]]. subst c.
   have[Reached[Capture[Age[Owner Raw]]]]:=Bindings old Member.
   split;first exact Reached. split;first exact Capture. split;first exact Age. split;first exact Owner.
   exact(ActualSources _ InCells).
 - split.
   + exact(IMPCMaterializedLiveOrder.IMPCMaterializedLiveOrder.actual_cells_order choices initial whole current entry last origins items sources owners cells Flow Projected).
   + split.
     * move=>owner Token. have[c[rest[Shape[Stage PC]]]]:=WB owner Token.
       exists(decorate index c),(map(decorate index)rest). split;first by rewrite/cells Shape.
       exact(conj Stage PC).
     * split.
       -- move=>owner Token. have[c[Member[Stage PC]]]:=EX owner Token.
          exists(decorate index c). split;last exact(conj Stage PC). apply List.in_map. exact Member.
       -- exact(conj(labels index bare)Align).
Qed.
Print Assumptions actual_cells.
End IMPCActualLiveMaterialization.
