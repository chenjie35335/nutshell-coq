From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances ActualRegisterLane.
From NutProof Require MisaFrontendIMControls MisaFrontendIMClockAgreement MisaInitialRegisterSeeds MisaResetOverwriteAnchors MisaOldStateFeedback MisaEpochOriginalAssertion GPRPhaseOriginalBindings GPRPhaseOriginalInitial MemoryWidthInitialInactiveSnapshot CheckerValidInitialization FrontendIMInstructionDomain LoadSynchronizedReceiptExecution.
Module MisaFrontendIMStrictRun.
Module Controls:=MisaFrontendIMControls.MisaFrontendIMControls.
Module Clock:=MisaFrontendIMClockAgreement.MisaFrontendIMClockAgreement.
Module Seed:=MisaInitialRegisterSeeds.MisaInitialRegisterSeeds.
Module Epoch:=MisaEpochOriginalAssertion.MisaEpochOriginalAssertion.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Local Opaque lo_module_0_stmts R.eval_module.
Theorem actual_live_equal choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 Store.acc 41911%num(A.lane_store(P.actual choices current))=Store.acc 9697%num(A.lane_store(P.actual choices current)).
Proof.
 move=>Init Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Initialize Evaluate Prefix Trace0|before after records Past IH Link Eval].
 - cbn[P.point_of P.actual].
   by rewrite(Seed.first_dut choices reset_inputs initial(F.Cycle 0)inputs states view Initialize)(Seed.first_reference choices reset_inputs initial(F.Cycle 0)inputs states view Initialize).
 - have[NoWrite NoChoice]:=Controls.actual_point_controls choices reset_sample initial whole Init Domain before records Past.
   destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   cbn[P.point_of P.actual]in IH,NoWrite,NoChoice|-*.
   have Next:=Clock.next_live_equal v0 IH NoWrite NoChoice.
   rewrite(MisaResetOverwriteAnchors.MisaResetOverwriteAnchors.adjacent_dut choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1)(MisaOldStateFeedback.MisaOldStateFeedback.adjacent_reference choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1). exact Next.
Qed.
Lemma assertion_from_predicate {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 (LoFormalVerification.LoFormalVerification.expr_true choices phase[::](F.PropertyEnable 44)lo_module_0_ports lo_module_0_stmts lo_assert_44_enable(V.view_state view) ->Store.acc 8704%num(A.lane_store view)=[::true]) ->
 lo_assert_backend_wbu_checker_assert_53_44 choices phase states.
Proof.
 move=>Predicate. unfold lo_assert_backend_wbu_checker_assert_53_44.
 apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts 44 choices phase lo_assert_44_enable lo_assert_44_predicate states x0_top_lookup x0_instance_free)).
 rewrite(V.view_root view). move=>Enabled. split.
 - exact(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_type _ Epoch.predicate_canonical).
 - change(Some(Store.acc 8704%num(A.lane_store view))=Some[::true]). by rewrite(Predicate Enabled).
Qed.
Theorem original_at_point choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 lo_assert_backend_wbu_checker_assert_53_44 choices(F.Cycle(P.cycle choices current))(P.states choices current).
Proof.
 move=>Init Domain current records Execution.
 have Live:=actual_live_equal choices reset_sample initial whole Init Domain current records Execution.
 have[_ NoChoiceCurrent]:=Controls.actual_point_controls choices reset_sample initial whole Init Domain current records Execution.
 destruct Execution as[reset_inputs inputs states view Initialize Evaluate Prefix Trace0|before after records Past Link Eval].
 - cbn[P.point_of P.cycle P.states P.actual]. apply(assertion_from_predicate view). move=>Enabled.
   have[Valid _]:=Epoch.enabled_controls view Enabled.
   have Invalid:=CheckerValidInitialization.CheckerValidInitialization.first_edge_reference_valid_zero choices reset_inputs initial(F.Cycle 0)inputs states view Initialize.
   rewrite Invalid in Valid. discriminate Valid.
 - have[NoWrite _]:=Controls.actual_point_controls choices reset_sample initial whole Init Domain before records Past.
   destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   cbn[P.point_of P.cycle P.states P.actual]in Live,NoChoiceCurrent,NoWrite|-*.
   apply(assertion_from_predicate v1). move=>Enabled.
   exact(Clock.original_predicate choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1 Live NoWrite NoChoiceCurrent Enabled).
Qed.
Theorem original_initial choices sample initial:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]sample true=Some initial ->lo_assert_backend_wbu_checker_assert_53_44 choices F.Initial initial.
Proof.
 move=>Initialize.
 have[view _]:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.successful_initial_view choices sample initial Initialize.
 have Zero:=GPRPhaseOriginalInitial.GPRPhaseOriginalInitial.initial_commit_zero choices sample initial(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view)Initialize(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view).
 unfold lo_assert_backend_wbu_checker_assert_53_44.
 apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts 44 choices F.Initial lo_assert_44_enable lo_assert_44_predicate initial x0_top_lookup x0_instance_free)).
 rewrite(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view). move=>Enabled. exfalso.
 have[Commit _]:=Epoch.enable_bits choices F.Initial _ Enabled.
 rewrite Zero in Commit. discriminate Commit.
Qed.
End MisaFrontendIMStrictRun.
Print Assumptions MisaFrontendIMStrictRun.actual_live_equal.
Print Assumptions MisaFrontendIMStrictRun.original_at_point.
Print Assumptions MisaFrontendIMStrictRun.original_initial.
