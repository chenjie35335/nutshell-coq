From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCConcreteCausalLedger IMCPCInitialFrontend IMCPCExpectedCursorInitial IMCFetchPendingInitialEmpty FetchPNPCUnanchoredSeeds.
Module IMCPCConcreteInitialization.
Definition first_point:=IMCPCInitialFrontend.IMCPCInitialFrontend.first_point.
Arguments first_point choices {initial inputs states} view.
Theorem actual_initial choices reset_inputs initial whole inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle 0)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole(first_point choices view)[::] ->
 IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.joint choices initial whole(first_point choices view).
Proof.
 move=>Init Eval Run.
 have Reference:=IMCPCExpectedCursorInitial.IMCPCExpectedCursorInitial.actual_first choices reset_inputs initial inputs states view Init Eval.
 have Empty:=IMCFetchPendingInitialEmpty.IMCFetchPendingInitialEmpty.actual_empty choices reset_inputs initial inputs states view Init.
 have PC:=FetchPNPCUnanchoredSeeds.FetchPNPCUnanchoredSeeds.first_pc choices initial whole(first_point choices view)[::]Run Logic.eq_refl.
 have Idle:=IMCPCInitialFrontend.IMCPCInitialFrontend.actual_idle choices reset_inputs initial inputs states view Init.
 refine {|IMCPCJointSchema.IMCPCJointSchema.expected:=(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.initial_shadow(ActualRegisterLane.ActualRegisterLane.lane_store view)).1;
 IMCPCJointSchema.IMCPCJointSchema.last_retired:=(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.initial_shadow(ActualRegisterLane.ActualRegisterLane.lane_store view)).2;
 IMCPCJointSchema.IMCPCJointSchema.actual_effect_replay:=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.first choices initial whole reset_inputs inputs states view Init Eval Run;
 IMCPCJointSchema.IMCPCJointSchema.expected_reference:=Reference;
 IMCPCJointSchema.IMCPCJointSchema.cache:=None;IMCPCJointSchema.IMCPCJointSchema.relay:=None;
 IMCPCJointSchema.IMCPCJointSchema.physical_q:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.cleared;
 IMCPCJointSchema.IMCPCJointSchema.physical_seed:=first_point choices view;IMCPCJointSchema.IMCPCJointSchema.pending:=None;
 IMCPCJointSchema.IMCPCJointSchema.physical_history:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.start choices initial whole reset_inputs inputs states view Init Eval;
 IMCPCJointSchema.IMCPCJointSchema.owners:=fun _=>None;IMCPCJointSchema.IMCPCJointSchema.front_entry:=None;IMCPCJointSchema.IMCPCJointSchema.front_last:=None;
 IMCPCJointSchema.IMCPCJointSchema.front_origins:=fun _=>DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared;
 IMCPCJointSchema.IMCPCJointSchema.front_items:=[::];IMCPCJointSchema.IMCPCJointSchema.front_sources:=fun _=>None;
 IMCPCJointSchema.IMCPCJointSchema.frontend_history:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.start choices initial whole reset_inputs inputs states view Init Eval;
 IMCPCJointSchema.IMCPCJointSchema.cells:=[::];IMCPCJointSchema.IMCPCJointSchema.cursor:=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput(zeros 39);IMCPCJointSchema.IMCPCJointSchema.cursor_causes:=[::]|}.
 - reflexivity.
 - by move=>c Member;inversion Member.
 - exact(SSorted_nil _).
 - by move=>owner Token;discriminate Token.
 - by move=>owner Token;discriminate Token.
 - split;first exact Idle.
   rewrite/IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued Empty. cbn[IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from]. exact(Logic.eq_sym PC).
 - by move=>c Member;inversion Member.
 - by move=>cause Member;inversion Member.
 - move=>Reset. left. rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.initial_shadow Reset. reflexivity.
Qed.
Print Assumptions actual_initial.
End IMCPCConcreteInitialization.
