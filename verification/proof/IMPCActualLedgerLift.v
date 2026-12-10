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
From NutProof Require IMPCGeneratedCausalLedger.
From NutProof Require IMPCActualCausalRoutes.
Module IMPCActualLedgerLift.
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
Module R:=IMPCActualCausalRoutes.IMPCActualCausalRoutes.
Lemma pending_lift choices initial whole current expected cursor cause:
 Gen.pending choices initial whole current expected cursor cause ->R.pending choices initial whole current expected cursor cause.
Proof.
 move=>[parent[first[e[a[cs[Born[Quiet[Member[Expected Cursor]]]]]]]]].
 exists parent,first,e,a,cs. split;first exact(R.legacy choices initial whole parent first e a cs Born).
 exact(conj Quiet(conj Member(conj Expected Cursor))).
Qed.
Lemma cell_lift choices initial whole expected c cause:
 Gen.cell_fact choices initial whole expected c cause ->R.cell_fact choices initial whole expected c cause.
Proof.
 move=>[parent[first[child[records[e[a[cs[Born[Quiet[Run[Capture[Id[Store[Member[Expected PC]]]]]]]]]]]]]]].
 exists parent,first,child,records,e,a,cs.
 split;first exact(R.legacy choices initial whole parent first e a cs Born).
 exact(conj Quiet(conj Run(conj Capture(conj Id(conj Store(conj Member(conj Expected PC))))))).
Qed.
Lemma chain_lift choices initial whole current expected cells cursor debts:
 K.cells_from(Gen.instance choices initial whole current)expected cells cursor debts ->
 K.cells_from(R.instance choices initial whole current)expected cells cursor debts.
Proof.
 elim:cells expected=>[|c rest IH]expected /=.
 - move=>[Good|[[cause[Member[Bad Explains]]]|Blocked]].
   + by left.
   + right;left. exists cause. split;first exact Member. split;first exact Bad.
     exact(pending_lift choices initial whole current expected cursor cause Explains).
   + right;right. exact(R.redirect_blocked choices initial whole current expected cursor Blocked).
 - move=>[Head Tail]. split;last exact(IH _ Tail).
   destruct Head as[Good|[cause[Member[Bad Explains]]]];first by left.
   right. exists cause. split;first exact Member. split;first exact Bad.
   exact(cell_lift choices initial whole expected c cause Explains).
Qed.
Theorem joint_lift choices initial whole current(state:K.joint choices initial whole current(Gen.instance choices initial whole current)):
 K.joint choices initial whole current(R.instance choices initial whole current).
Proof.
 refine {|K.expected:=K.expected _ _ _ _ _ state;
 K.last_retired:=K.last_retired _ _ _ _ _ state;
 K.actual_effect_replay:=K.actual_effect_replay _ _ _ _ _ state;
 K.expected_reference:=K.expected_reference _ _ _ _ _ state;
 K.cache:=K.cache _ _ _ _ _ state;
 K.relay:=K.relay _ _ _ _ _ state;
 K.physical_q:=K.physical_q _ _ _ _ _ state;
 K.physical_seed:=K.physical_seed _ _ _ _ _ state;
 K.pending:=K.pending _ _ _ _ _ state;
 K.physical_history:=K.physical_history _ _ _ _ _ state;
 K.owners:=K.owners _ _ _ _ _ state;
 K.front_entry:=K.front_entry _ _ _ _ _ state;
 K.front_last:=K.front_last _ _ _ _ _ state;
 K.front_origins:=K.front_origins _ _ _ _ _ state;
 K.front_items:=K.front_items _ _ _ _ _ state;
 K.front_sources:=K.front_sources _ _ _ _ _ state;
 K.frontend_history:=K.frontend_history _ _ _ _ _ state;
 K.cells:=K.cells _ _ _ _ _ state;
 K.cursor:=K.cursor _ _ _ _ _ state;
 K.live_complete:=K.live_complete _ _ _ _ _ state;
 K.live_sources:=K.live_sources _ _ _ _ _ state;
 K.live_order:=K.live_order _ _ _ _ _ state;
 K.writeback_source:=K.writeback_source _ _ _ _ _ state;
 K.execute_source:=K.execute_source _ _ _ _ _ state;
 K.cursor_source:=K.cursor_source _ _ _ _ _ state;
 K.cursor_causes:=K.cursor_causes _ _ _ _ _ state|}.
 - move=>c Member cause InCause. have[expected Fact]:=K.cell_causes_actual _ _ _ _ _ state c Member cause InCause.
   exists expected. exact(cell_lift choices initial whole expected c cause Fact).
 - move=>cause Member. have[expected[cursor Fact]]:=K.cursor_causes_actual _ _ _ _ _ state cause Member.
   exists expected,cursor. exact(pending_lift choices initial whole current expected cursor cause Fact).
 - move=>Clear. exact(chain_lift choices initial whole current _ _ _ _(K.captured_pc_chain _ _ _ _ _ state Clear)).
Defined.
Print Assumptions joint_lift.
End IMPCActualLedgerLift.
