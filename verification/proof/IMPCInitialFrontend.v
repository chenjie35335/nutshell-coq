From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCJointInvariantDraft IMFetchPendingInitialEmpty FetchPNPCUnanchoredSeeds DUTIBFStateInitialization DUTIBFStateBindings.
Module IMPCInitialFrontend.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module P:=J.P. Module A:=J.A. Module V:=J.V. Module G:=J.G. Module H:=J.H.
Module C:=LoCircuit.LoCircuit.
Module BI:=DUTIBFStateInitialization.DUTIBFStateInitialization.
Module BB:=DUTIBFStateBindings.DUTIBFStateBindings.
Definition first_point choices initial inputs states
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states):P.point choices:=
 P.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None.
Arguments first_point choices {initial inputs states} view.
Theorem actual_idle choices reset_inputs initial inputs states
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 Store.acc 51294%num(A.lane_store view)=from_nat 2 0.
Proof.
 move=>Init. have[root[Root[_ Seed]]]:=BI.initial_zero choices reset_inputs initial Init.
 have Carry:=A.lane_current_carry view 51294%num 2 46572%num BB.state_decl_prefix BB.state_decl_suffix root Root BB.state_decl_split BB.state_decl_after BI.pending_frame.
 by rewrite Carry Seed.
Qed.
(* This initializes the full actual frontend/owner representation. The sole
   reference-match argument is the separately proved initial Ref NEXT leaf;
   it is a local composition input and is not installed as an IM scope. *)
Theorem initial_joint_from_reference choices reset_inputs initial whole inputs states
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle 0)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 J.S.execution choices initial whole(first_point choices view)[::] ->
 E.reference_match choices(first_point choices view)(E.initial_shadow(A.lane_store view)).1 ->
 J.joint choices initial whole(first_point choices view).
Proof.
 move=>Init Eval Run Reference.
 have Empty:=IMFetchPendingInitialEmpty.IMFetchPendingInitialEmpty.actual_empty choices reset_inputs initial inputs states view Init.
 have PC:=FetchPNPCUnanchoredSeeds.FetchPNPCUnanchoredSeeds.first_pc choices initial whole(first_point choices view)[::]Run Logic.eq_refl.
 have Idle:=actual_idle choices reset_inputs initial inputs states view Init.
 refine {|J.expected:=(E.initial_shadow(A.lane_store view)).1;
 J.last_retired:=(E.initial_shadow(A.lane_store view)).2;
 J.actual_effect_replay:=E.first choices initial whole reset_inputs inputs states view Init Eval Run;
 J.expected_reference:=Reference;
 J.cache:=None;J.relay:=None;
 J.physical_q:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.cleared;
 J.physical_seed:=first_point choices view;J.pending:=None;
 J.physical_history:=H.start choices initial whole reset_inputs inputs states view Init Eval;
 J.owners:=fun _=>None;J.front_entry:=None;J.front_last:=None;
 J.front_origins:=fun _=>DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared;
 J.front_items:=[::];J.front_sources:=fun _=>None;
 J.frontend_history:=G.start choices initial whole reset_inputs inputs states view Init Eval;
 J.cells:=[::];J.cursor:=J.AwaitInput(zeros 39)|}.
 - reflexivity.
 - by move=>c Member;inversion Member.
 - exact(SSorted_nil _).
 - by move=>owner Token;discriminate Token.
 - by move=>owner Token;discriminate Token.
 - split;first exact Idle.
   rewrite/J.L.queued Empty. cbn[J.L.pending_sources J.M.chain_from]. exact(Logic.eq_sym PC).
 - move=>Reset. rewrite/E.initial_shadow Reset. reflexivity.
Qed.
Print Assumptions actual_idle.
Print Assumptions initial_joint_from_reference.
End IMPCInitialFrontend.
