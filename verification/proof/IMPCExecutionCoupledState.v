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
From NutProof Require IMPCActualSuccessorLedger IMPCReceiptCausalProvenance IMPCReceiptLedgerLift.
Module IMPCExecutionCoupledState.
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
Module EP:=IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.
Definition plain_cursor(claim:J.cursor_claim):Prop:=match claim with J.OddBlocked _ _=>False|_=>True end.
Definition physical_suffix choices initial whole current(cells:seq J.cell)cursor debts:Prop:=
 match cells with[::]=>True|c::rest=>K.cells_from(R.instance choices initial whole current)(J.cell_prediction c)rest cursor debts end.
Record coupled choices initial whole(current:P.point choices):Type:={
 ledger:Gen.ledger;
 generated:Gen.history choices initial whole current ledger;
 joint:K.joint choices initial whole current(EP.instance choices initial whole current);
 cursor_plain:plain_cursor(K.cursor _ _ _ _ _ joint);
 cell_labels:forall c,List.In c(K.cells _ _ _ _ _ joint) ->J.cell_causes c=Gen.capture_causes ledger(J.capture_id c);
 pending_labels:K.cursor_causes _ _ _ _ _ joint=Gen.pending_causes ledger;
 pending_realizes:forall cause,List.In cause(Gen.pending_causes ledger) ->exists expected,R.pending choices initial whole current expected(J.next_cf_pc(K.cursor _ _ _ _ _ joint))cause;
 suffix:physical_suffix choices initial whole current(K.cells _ _ _ _ _ joint)(J.next_cf_pc(K.cursor _ _ _ _ _ joint))(Gen.pending_causes ledger);
 successors:SL.chain choices initial whole current(K.cells _ _ _ _ _ joint)(J.next_cf_pc(K.cursor _ _ _ _ _ joint))(Gen.pending_causes ledger)
}.
Theorem empty choices initial whole current
 (state:K.joint choices initial whole current(R.instance choices initial whole current)):
 plain_cursor(K.cursor _ _ _ _ _ state) ->Gen.history choices initial whole current Gen.empty ->K.cells _ _ _ _ _ state=[::] ->K.cursor_causes _ _ _ _ _ state=[::] ->
 coupled choices initial whole current.
Proof.
 move=>Plain History Cells Pending.
 refine {|ledger:=Gen.empty;generated:=History;
 joint:=IMPCReceiptLedgerLift.IMPCReceiptLedgerLift.joint_lift choices initial whole current state;cursor_plain:=Plain|}.
 - move=>c Member. change(List.In c(K.cells _ _ _ _ _ state))in Member. rewrite Cells in Member. exact(False_rect _ Member).
 - change(K.cursor_causes _ _ _ _ _ state=[::]). exact Pending.
 - move=>cause Member. exact(False_rect _ Member).
 - change(physical_suffix choices initial whole current(K.cells _ _ _ _ _ state)(J.next_cf_pc(K.cursor _ _ _ _ _ state))[::]). rewrite Cells. exact I.
 - change(SL.chain choices initial whole current(K.cells _ _ _ _ _ state)(J.next_cf_pc(K.cursor _ _ _ _ _ state))[::]). rewrite Cells. exact I.
Qed.
Print Assumptions empty.
End IMPCExecutionCoupledState.
