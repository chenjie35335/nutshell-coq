From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances ActualRegisterLane.
From NutProof Require MisaFrontendIMCLegalControls MisaFrontendIMClockAgreement MisaInitialRegisterSeeds MisaIMCResetFacts MisaOldStateFeedback MisaIMCAssertionControls MemoryWidthInitialInactiveValues ReferenceValidTypes ReferenceValidCommit MemoryWidthInitialInactiveSnapshot CheckerValidInitialization FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptExecution.
Module MisaFrontendIMCLegalStrictRun.
Local Theorem initial_commit_zero choices inputs states actual:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 LoCircuit.LoCircuit.state_at[::]states=Some actual ->Store.acc 8603%num(LoCircuit.LoCircuit.current_values actual)=[::false].
Proof.
 move=>Initialize Root.
 have[view _]:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.successful_initial_view choices inputs states Initialize.
 have[state[Found[Current Next]]]:=CheckerValidInitialization.CheckerValidInitialization.initial_checker_valid_zero choices inputs states Initialize.
 have Same:state=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view.
 { rewrite(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view)in Found. injection Found. exact(fun Equal=>Logic.eq_sym Equal). }
 subst state.
 have Typ:=MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.commit_wire_type view 8603%num ltac:(cbn[ReferenceValidTypes.reference_valid_runtime_wires List.In];tauto).
 have Connection:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.connections view 8603%num(@Eref VarOrder.T 8388%num)ltac:(apply ReferenceValidCommit.reference_valid_connection_pending;cbn[ReferenceValidCommit.reference_valid_connections List.In];tauto).
 have Word:=MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.connection_one view 8603%num 8388%num Typ ltac:(unfold MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.store;rewrite Current;reflexivity)Connection.
 have Equal:actual=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view.
 { rewrite(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view)in Root. injection Root. exact(fun Equal=>Logic.eq_sym Equal). }
 subst actual. exact Word.
Qed.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem actual_live_equal choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 Store.acc 41911%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=Store.acc 9697%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Proof.
 move=>Init Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Initialize Evaluate Prefix Trace0|before after records Past IH Link Eval].
 - cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual].
   by rewrite(MisaInitialRegisterSeeds.MisaInitialRegisterSeeds.first_dut choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view Initialize)(MisaInitialRegisterSeeds.MisaInitialRegisterSeeds.first_reference choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view Initialize).
 - have[NoWrite NoChoice]:=MisaFrontendIMCLegalControls.MisaFrontendIMCLegalControls.actual_point_controls choices reset_sample initial whole Init Domain before records Past.
   destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in IH,NoWrite,NoChoice|-*.
   have Next:=MisaFrontendIMClockAgreement.MisaFrontendIMClockAgreement.next_live_equal v0 IH NoWrite NoChoice.
   rewrite(MisaIMCResetFacts.MisaIMCResetFacts.adjacent_dut choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1)(MisaOldStateFeedback.MisaOldStateFeedback.adjacent_reference choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1). exact Next.
Qed.
Lemma assertion_from_predicate {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 (LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 44)lo_module_0_ports lo_module_0_stmts lo_assert_44_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->Store.acc 8704%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]) ->
 lo_assert_backend_wbu_checker_assert_53_44 choices phase states.
Proof.
 move=>Predicate. unfold lo_assert_backend_wbu_checker_assert_53_44.
 apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts 44 choices phase lo_assert_44_enable lo_assert_44_predicate states x0_top_lookup x0_instance_free)).
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view). move=>Enabled. split.
 - exact(MisaIMCAssertionControls.MisaIMCAssertionControls.canonical_type _ MisaIMCAssertionControls.MisaIMCAssertionControls.predicate_canonical).
 - change(Some(Store.acc 8704%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=Some[::true]). by rewrite(Predicate Enabled).
Qed.
Theorem original_at_point choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 lo_assert_backend_wbu_checker_assert_53_44 choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current).
Proof.
 move=>Init Domain current records Execution.
 have Live:=actual_live_equal choices reset_sample initial whole Init Domain current records Execution.
 have[_ NoChoiceCurrent]:=MisaFrontendIMCLegalControls.MisaFrontendIMCLegalControls.actual_point_controls choices reset_sample initial whole Init Domain current records Execution.
 destruct Execution as[reset_inputs inputs states view Initialize Evaluate Prefix Trace0|before after records Past Link Eval].
 - cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]. apply(assertion_from_predicate view). move=>Enabled.
   have[Valid _]:=MisaIMCAssertionControls.MisaIMCAssertionControls.enabled_controls view Enabled.
   have Invalid:=CheckerValidInitialization.CheckerValidInitialization.first_edge_reference_valid_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view Initialize.
   rewrite Invalid in Valid. discriminate Valid.
 - have[NoWrite _]:=MisaFrontendIMCLegalControls.MisaFrontendIMCLegalControls.actual_point_controls choices reset_sample initial whole Init Domain before records Past.
   destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in Live,NoChoiceCurrent,NoWrite|-*.
   apply(assertion_from_predicate v1). move=>Enabled.
   exact(MisaFrontendIMClockAgreement.MisaFrontendIMClockAgreement.original_predicate choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 Live NoWrite NoChoiceCurrent Enabled).
Qed.
Theorem original_initial choices sample initial:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]sample true=Some initial ->lo_assert_backend_wbu_checker_assert_53_44 choices LoFormalExpr.LoFormalExpr.Initial initial.
Proof.
 move=>Initialize.
 have[view _]:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.successful_initial_view choices sample initial Initialize.
 have Zero:=initial_commit_zero choices sample initial(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view)Initialize(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view).
 unfold lo_assert_backend_wbu_checker_assert_53_44.
 apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts 44 choices LoFormalExpr.LoFormalExpr.Initial lo_assert_44_enable lo_assert_44_predicate initial x0_top_lookup x0_instance_free)).
 rewrite(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view). move=>Enabled. exfalso.
 have[Commit _]:=MisaIMCAssertionControls.MisaIMCAssertionControls.enable_bits choices LoFormalExpr.LoFormalExpr.Initial _ Enabled.
 rewrite Zero in Commit. discriminate Commit.
Qed.
End MisaFrontendIMCLegalStrictRun.


