From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances LoExpressionFacts.
From NutProof Require IMPCHeadOriginal45Observation IMPCHeadBankExecutionAssembly GPRPhaseOriginalBindings.
Module OriginalPC45HeadAssertion.
Module Obs:=IMPCHeadOriginal45Observation.IMPCHeadOriginal45Observation.
Module Assembly:=IMPCHeadBankExecutionAssembly.IMPCHeadBankExecutionAssembly.
Module Head:=IMPCJointHeadInterface.IMPCJointHeadInterface.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module Format:=PC45ObservedFormatBoundary.PC45ObservedFormatBoundary.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module B:=GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.
Lemma canonical_guard:TE.vtyp 8707%num X0TypeEnvironment.X0TypeEnvironment.canonical_types=Fuint 1.
Proof. apply(B.canonical_type 8707%num). vm_compute. reflexivity. Qed.
Lemma canonical_predicate:TE.vtyp 8706%num X0TypeEnvironment.X0TypeEnvironment.canonical_types=Fuint 1.
Proof. apply(B.canonical_type 8706%num). vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts lo_module_0_ports TE.vtyp.
Lemma asserted_from_value {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 (is_zero(C.value Format.enable_expression(A.lane_store view)(V.view_types view))=false ->
 is_zero(Store.acc 8706%num(A.lane_store view))=false) ->
 lo_assert_backend_wbu_checker_assert_52_45 choices phase states.
Proof.
 move=>Safe. unfold lo_assert_backend_wbu_checker_assert_52_45.
 apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts 45 choices phase lo_assert_45_enable lo_assert_45_predicate states x0_top_lookup x0_instance_free)).
 rewrite(V.view_root view). move=>[_ Enabled].
 change(F.formal_value choices phase[::](F.PropertyEnable 45)lo_assert_45_enable(A.lane_store view)X0TypeEnvironment.X0TypeEnvironment.canonical_types=Some[::true])in Enabled.
 rewrite(F.invalid_free_value lo_assert_45_enable choices phase[::](F.PropertyEnable 45)(A.lane_store view)X0TypeEnvironment.X0TypeEnvironment.canonical_types(erefl true))in Enabled.
 have CT:=X0TypeEnvironment.X0TypeEnvironment.x0_canonical_commit_type.
 have AT:=PC45ActualEnable.PC45ActualEnable.field_type view 8603%num(Fuint 1)ltac:(cbn[PC45ActualEnable.PC45ActualEnable.fields List.In];tauto).
 have GT:=proj1(V.view_nodes view 8707%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 9019%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(apply PC45EnableBindings.PC45EnableBindings.pending;cbn[PC45EnableBindings.PC45EnableBindings.statements List.In];tauto)).
 change(TE.vtyp 8707%num(V.view_types view)=Fuint 1)in GT.
 have Same:C.value lo_assert_45_enable(A.lane_store view)X0TypeEnvironment.X0TypeEnvironment.canonical_types=C.value Format.enable_expression(A.lane_store view)(V.view_types view).
 { unfold lo_assert_45_enable,Format.enable_expression. rewrite !value_binary.
   cbn[LoFirrtl.type_of_fexpr]. by rewrite CT canonical_guard AT GT. }
 rewrite Same in Enabled.
 have Active:is_zero(C.value Format.enable_expression(A.lane_store view)(V.view_types view))=false by rewrite(Some_inj Enabled).
 have Good:=Safe Active.
 have Value:Store.acc 8706%num(A.lane_store view)=[::true].
 { rewrite PCOriginalComparisonView.PCOriginalComparisonView.comparison_equation in Good|-*.
   case:(Store.acc 8601%num(A.lane_store view)==Store.acc 9020%num(A.lane_store view))in Good|-*;first reflexivity. discriminate Good. }
 unfold LoFormalVerification.LoFormalVerification.expr_true. fold X0TypeEnvironment.X0TypeEnvironment.canonical_types.
 split;first exact canonical_predicate.
 change(Some(Store.acc 8706%num(A.lane_store view))=Some[::true]). by rewrite Value.
Qed.
Theorem actual_next choices inputs initial before after records(head:Head.view choices initial(Prefix.samples inputs)before):
 S.execution choices initial(Prefix.samples inputs)before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 (forall c,List.In c(Head.cells _ _ _ _ head) ->J.observed_raw_compatibility choices initial(Prefix.samples inputs)before c) ->
 Format.observed_format choices inputs initial ->
 lo_assert_backend_wbu_checker_assert_52_45 choices(F.Cycle(P.cycle choices after))(P.states choices after).
Proof.
 move=>Past Link Eval Compatible Formats.
 apply(asserted_from_value(P.actual choices after)).
 exact(Obs.actual_predicate choices inputs initial before after records head Past Link Eval Compatible Formats).
Qed.
Theorem original_at_point choices inputs initial current records:
 Assembly.actual_joint_observation_infrastructure choices inputs initial ->
 Assembly.initialize choices inputs initial ->lo_assumptions_along choices inputs ->
 IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(Prefix.samples inputs) ->
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial(Prefix.samples inputs) ->
 IMObservedDIVCommitBoundary.IMObservedDIVCommitBoundary.observed_boundary choices inputs initial ->
 Format.observed_format choices inputs initial ->
 S.execution choices initial(Prefix.samples inputs)current records ->
 lo_assert_backend_wbu_checker_assert_52_45 choices(F.Cycle(P.cycle choices current))(P.states choices current).
Proof.
 move=>Infrastructure Init Along Domain Startup Div Formats History.
 destruct History as[reset_inputs inputs0 states view First Eval PrefixRun Trace|before after records Past Link Eval].
 - apply(asserted_from_value view). move=>Enabled.
   have Observed:=proj1(Format.enable_exact view)Enabled.
   have[Reset Valid]:=Obs.observed_fields view Observed.
   have Run:=S.first choices initial(Prefix.samples inputs)reset_inputs inputs0 states view First Eval PrefixRun Trace.
   have Zero:=IMPCExpectedCursorQuietStep.IMPCExpectedCursorQuietStep.checker_empty_valid_zero choices initial(Prefix.samples inputs)_ _ Run(erefl None).
   change(is_zero(Store.acc 9772%num(A.lane_store view))=true)in Zero.
   rewrite Valid in Zero. discriminate Zero.
 - have[head Compatible]:=Infrastructure Init Along Domain Startup Div Formats before records Past.
   exact(actual_next choices inputs initial before after records head Past Link Eval Compatible Formats).
Qed.
End OriginalPC45HeadAssertion.
