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
Module IMPCActualPayloadTransport.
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
Definition payload(c:J.cell):= (J.capture_id c,J.capture_store c,J.cell_causes c).
Definition same_payload(a b:J.cell):Prop:=payload a=payload b.
Lemma from_origins index left right:
 map origin left=map origin right ->
 (forall c,List.In c left ->J.cell_causes c=index(J.capture_id c)) ->
 (forall c,List.In c right ->J.cell_causes c=index(J.capture_id c)) ->
 List.Forall2 same_payload left right.
Proof.
 elim:left right=>[|a rest IH][|b tail] /=;try discriminate.
 - move=>_ _ _. constructor.
 - move=>Equal LabelsLeft LabelsRight.
   have Head:=congr1 (fun xs=>hd None xs)Equal.
   have Tail:=congr1 (fun xs=>behead xs)Equal.
   cbn in Head,Tail. unfold origin in Head. injection Head as Id Store.
   constructor.
   + unfold same_payload,payload. rewrite Id Store(LabelsLeft a(or_introl Logic.eq_refl))(LabelsRight b(or_introl Logic.eq_refl))Id. reflexivity.
   + apply IH;first exact Tail.
     * move=>c Member. exact(LabelsLeft c(or_intror Member)).
     * move=>c Member. exact(LabelsRight c(or_intror Member)).
Qed.
Lemma pending_transport choices initial whole current a b cursor debts:
 same_payload a b ->SL.pending choices initial whole current a cursor debts ->SL.pending choices initial whole current b cursor debts.
Proof.
 destruct a as[ai astage astore acauses],b as[bi bstage bstore bcauses].
 move=>Same. unfold same_payload,payload in Same. cbn in Same. injection Same as Id Store Causes. subst. exact(fun P=>P).
Qed.
Lemma adjacent_transport choices initial whole a b c d:
 same_payload a b ->same_payload c d ->SL.adjacent choices initial whole a c ->SL.adjacent choices initial whole b d.
Proof.
 destruct a as[ai astage astore acauses],b as[bi bstage bstore bcauses],c as[ci cstage cstore ccauses],d as[di dstage dstore dcauses].
 move=>Same Next. unfold same_payload,payload in Same,Next. cbn in Same,Next.
 injection Same as Id Store Causes. injection Next as Id1 Store1 Causes1. subst. exact(fun P=>P).
Qed.
Theorem successor_chain choices initial whole current left right cursor debts:
 List.Forall2 same_payload left right ->SL.chain choices initial whole current left cursor debts ->SL.chain choices initial whole current right cursor debts.
Proof.
 move=>Align. induction Align as[|a b xs ys Same Align IH];first by [].
 destruct Align as[|c d xs ys Next Rest].
 - exact(pending_transport choices initial whole current a b cursor debts Same).
 - cbn[SL.chain]. move=>[Head Tail]. split;last exact(IH Tail).
   exact(adjacent_transport choices initial whole a b c d Same Next Head).
Qed.
Theorem pc_chain choices initial whole current expected left right cursor debts:
 List.Forall2 same_payload left right ->K.cells_from(R.instance choices initial whole current)expected left cursor debts ->
 K.cells_from(R.instance choices initial whole current)expected right cursor debts.
Proof.
 move=>Align. revert expected. induction Align as[|a b xs ys Same Align IH];first by [].
 destruct a as[ai astage astore acauses],b as[bi bstage bstore bcauses].
 unfold same_payload,payload in Same. cbn in Same. injection Same as Id Store Causes. subst.
 move=>expected[Head Tail]. split;first exact Head. exact(IH _ Tail).
Qed.
Print Assumptions successor_chain.
Print Assumptions pc_chain.
End IMPCActualPayloadTransport.
