From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCConcreteCausalLedger IMPCInitialFrontend IMPCExpectedCursorInitial.
From NutProof Require IMPCExecutionCoupledState IMPCActualCausalRoutes IMPCGeneratedCausalLedger.
Module IMPCExecutionInitialization.
Module EC:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.
Module AR:=IMPCActualCausalRoutes.IMPCActualCausalRoutes.
Module Gen:=IMPCGeneratedCausalLedger.IMPCGeneratedCausalLedger.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module K:=IMPCJointSchema.IMPCJointSchema.
Module Concrete:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module I:=IMPCInitialFrontend.IMPCInitialFrontend.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Definition first_point:=I.first_point.
Arguments first_point choices {initial inputs states} view.
Definition initial_joint choices reset_inputs initial whole inputs states
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle 0)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 S.execution choices initial whole(first_point choices view)[::] ->
 K.joint choices initial whole(first_point choices view)(AR.instance choices initial whole(first_point choices view)).
Proof.
 move=>Init Eval Run.
 pose proof (IMPCExpectedCursorInitial.IMPCExpectedCursorInitial.actual_first choices reset_inputs initial inputs states view Init Eval) as Reference.
 pose proof (IMFetchPendingInitialEmpty.IMFetchPendingInitialEmpty.actual_empty choices reset_inputs initial inputs states view Init) as Empty.
 pose proof (FetchPNPCUnanchoredSeeds.FetchPNPCUnanchoredSeeds.first_pc choices initial whole(first_point choices view)[::]Run Logic.eq_refl) as PC.
 pose proof (I.actual_idle choices reset_inputs initial inputs states view Init) as Idle.
 refine {|K.expected:=(E.initial_shadow(A.lane_store view)).1;
 K.last_retired:=(E.initial_shadow(A.lane_store view)).2;
 K.actual_effect_replay:=E.first choices initial whole reset_inputs inputs states view Init Eval Run;
 K.expected_reference:=Reference;
 K.cache:=None;K.relay:=None;
 K.physical_q:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.cleared;
 K.physical_seed:=first_point choices view;K.pending:=None;
 K.physical_history:=H.start choices initial whole reset_inputs inputs states view Init Eval;
 K.owners:=fun _=>None;K.front_entry:=None;K.front_last:=None;
 K.front_origins:=fun _=>DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared;
 K.front_items:=[::];K.front_sources:=fun _=>None;
 K.frontend_history:=G.start choices initial whole reset_inputs inputs states view Init Eval;
 K.cells:=[::];K.cursor:=J.AwaitInput(zeros 39);K.cursor_causes:=[::]|}.
 - reflexivity.
 - by move=>c Member;inversion Member.
 - exact(SSorted_nil _).
 - by move=>owner Token;discriminate Token.
 - by move=>owner Token;discriminate Token.
 - split;first exact Idle.
   rewrite/L.queued Empty. cbn[L.pending_sources M.chain_from]. exact(Logic.eq_sym PC).
 - by move=>c Member;inversion Member.
 - by move=>cause Member;inversion Member.
 - move=>Reset. left. rewrite/E.initial_shadow Reset. reflexivity.
Defined.
Theorem actual_initial choices reset_inputs initial whole inputs states
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle 0)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 S.execution choices initial whole(first_point choices view)[::] ->
 EC.coupled choices initial whole(first_point choices view).
Proof.
 move=>Init Eval Run.
 apply(EC.empty choices initial whole(first_point choices view)
   (initial_joint choices reset_inputs initial whole inputs states view Init Eval Run)).
 - rewrite /initial_joint /EC.plain_cursor /=. exact I.
 - exact(Gen.first choices initial whole(first_point choices view)[::]Run Logic.eq_refl).
 - rewrite /initial_joint /=. reflexivity.
 - rewrite /initial_joint /=. reflexivity.
Qed.
Print Assumptions actual_initial.
End IMPCExecutionInitialization.
