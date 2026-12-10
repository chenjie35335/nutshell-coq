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
From NutProof Require IMPCReceiptCausalProvenance IMPCActualPayloadTransport IMPCExecutionCoupledState.
Module IMPCExecutionChainTransport.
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
Module EP:=IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.
Module PT:=IMPCActualPayloadTransport.IMPCActualPayloadTransport.
Module State:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.
Lemma all_payload (PropOf:J.cell->Prop) left right:
 (forall a b,PT.same_payload a b ->PropOf a ->PropOf b) ->List.Forall2 PT.same_payload left right ->
 (forall c,List.In c left ->PropOf c) ->forall c,List.In c right ->PropOf c.
Proof.
 move=>Preserve Align. induction Align as[|a b xs ys Same Align IH];first by move=>_ c.
 move=>All c[At|Tail].
 - subst c. exact(Preserve a b Same(All a(or_introl Logic.eq_refl))).
 - exact(IH(fun c Member=>All c(or_intror Member))c Tail).
Qed.
Lemma origin_payload choices initial whole before after a b cause:
 PT.same_payload a b ->K.cell_origin(EP.instance choices initial whole before)a cause ->K.cell_origin(EP.instance choices initial whole after)b cause.
Proof.
 destruct a as[ai astage astore acauses],b as[bi bstage bstore bcauses].
 move=>Same. unfold PT.same_payload,PT.payload in Same. cbn in Same. injection Same as Id Store Causes. subst. exact(fun P=>P).
Qed.
Lemma causes_payload choices initial whole before after a b:
 PT.same_payload a b ->(forall cause,List.In cause(J.cell_causes a) ->K.cell_origin(EP.instance choices initial whole before)a cause) ->
 forall cause,List.In cause(J.cell_causes b) ->K.cell_origin(EP.instance choices initial whole after)b cause.
Proof.
 move=>Same Actual cause Member. have Causes:=congr1 snd Same. change(J.cell_causes a=J.cell_causes b)in Causes.
 apply(origin_payload choices initial whole before after a b cause Same). apply Actual. by rewrite Causes.
Qed.
Theorem payload_chain choices initial whole current expected left right cursor debts:
 List.Forall2 PT.same_payload left right ->K.cells_from(EP.instance choices initial whole current)expected left cursor debts ->
 K.cells_from(EP.instance choices initial whole current)expected right cursor debts.
Proof.
 move=>Align. revert expected. induction Align as[|a b xs ys Same Align IH];first by [].
 destruct a as[ai astage astore acauses],b as[bi bstage bstore bcauses].
 unfold PT.same_payload,PT.payload in Same. cbn in Same. injection Same as Id Store Causes. subst.
 move=>expected[Head Tail]. split;first exact Head. exact(IH _ Tail).
Qed.
Theorem physical_quiet choices initial whole before after expected cells cursor debts:
 W.quiet choices initial whole before after ->
 K.cells_from(R.instance choices initial whole before)expected cells cursor debts ->
 K.cells_from(R.instance choices initial whole after)expected cells cursor debts.
Proof.
 move=>Quiet. elim:cells expected=>[|c rest IH]expected /=.
 - move=>[Equal|[[cause[Member[Bad Explains]]]|Blocked]].
   + left. exact Equal.
   + right;left. exists cause. split;first exact Member. split;first exact Bad.
     exact(R.pending_transport choices initial whole before after expected cursor cause Explains(Debt.waiting_safe choices initial whole before after Quiet)).
   + right;right. exact(R.blocked_transport choices initial whole before after expected cursor Blocked Quiet).
 - move=>[Head Tail]. split;first exact Head. exact(IH _ Tail).
Qed.
Theorem execution_quiet choices initial whole before after expected cells cursor debts:
 W.quiet choices initial whole before after ->
 K.cells_from(EP.instance choices initial whole before)expected cells cursor debts ->
 K.cells_from(EP.instance choices initial whole after)expected cells cursor debts.
Proof.
 move=>Quiet. elim:cells expected=>[|c rest IH]expected /=.
 - move=>[Equal|[[cause[Member[Bad Explains]]]|Blocked]].
   + left. exact Equal.
   + right;left. exists cause. split;first exact Member. split;first exact Bad.
     exact(EP.pending_transport choices initial whole before after expected cursor cause Explains(Debt.waiting_safe choices initial whole before after Quiet)).
   + right;right. exact(R.blocked_transport choices initial whole before after expected cursor Blocked Quiet).
 - move=>[Head Tail]. split;first exact Head. exact(IH _ Tail).
Qed.
Theorem suffix_quiet choices initial whole before after cells cursor debts:
 W.quiet choices initial whole before after ->State.physical_suffix choices initial whole before cells cursor debts ->
 State.physical_suffix choices initial whole after cells cursor debts.
Proof. move=>Quiet. destruct cells as[|c rest];first by []. exact(physical_quiet choices initial whole before after _ rest cursor debts Quiet). Qed.
Theorem suffix_payload choices initial whole current left right cursor debts:
 List.Forall2 PT.same_payload left right ->State.physical_suffix choices initial whole current left cursor debts ->
 State.physical_suffix choices initial whole current right cursor debts.
Proof.
 move=>Align. destruct Align as[|a b xs ys Same Align];first by [].
 destruct a as[ai astage astore acauses],b as[bi bstage bstore bcauses].
 unfold PT.same_payload,PT.payload in Same. cbn in Same. injection Same as Id Store Causes. subst.
 exact(PT.pc_chain choices initial whole current _ xs ys cursor debts Align).
Qed.
Print Assumptions execution_quiet.
Print Assumptions suffix_payload.
End IMPCExecutionChainTransport.
