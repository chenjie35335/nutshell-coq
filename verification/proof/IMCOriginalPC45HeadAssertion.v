From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances LoExpressionFacts.
From NutProof Require IMCPCHeadOriginal45Observation IMCPCHeadBankExecutionAssembly GPRPhaseOriginalBindings.
Module IMCOriginalPC45HeadAssertion.














Lemma canonical_guard:TE.vtyp 8707%num X0TypeEnvironment.X0TypeEnvironment.canonical_types=Fuint 1.
Proof. apply(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_type 8707%num). vm_compute. reflexivity. Qed.
Lemma canonical_predicate:TE.vtyp 8706%num X0TypeEnvironment.X0TypeEnvironment.canonical_types=Fuint 1.
Proof. apply(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_type 8706%num). vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts lo_module_0_ports TE.vtyp.
Lemma asserted_from_value {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 (is_zero(LoCircuit.LoCircuit.value IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.enable_expression(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))=false ->
 is_zero(Store.acc 8706%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false) ->
 lo_assert_backend_wbu_checker_assert_52_45 choices phase states.
Proof.
 move=>Safe. unfold lo_assert_backend_wbu_checker_assert_52_45.
 apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts 45 choices phase lo_assert_45_enable lo_assert_45_predicate states x0_top_lookup x0_instance_free)).
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view). move=>[_ Enabled].
 change(LoFormalExpr.LoFormalExpr.formal_value choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 45)lo_assert_45_enable(ActualRegisterLane.ActualRegisterLane.lane_store view)X0TypeEnvironment.X0TypeEnvironment.canonical_types=Some[::true])in Enabled.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value lo_assert_45_enable choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 45)(ActualRegisterLane.ActualRegisterLane.lane_store view)X0TypeEnvironment.X0TypeEnvironment.canonical_types(erefl true))in Enabled.
 have CT:=X0TypeEnvironment.X0TypeEnvironment.x0_canonical_commit_type.
 have AT:=PC45ActualEnable.PC45ActualEnable.field_type view 8603%num(Fuint 1)ltac:(cbn[PC45ActualEnable.PC45ActualEnable.fields List.In];tauto).
 have GT:=proj1(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8707%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 9019%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(apply PC45EnableBindings.PC45EnableBindings.pending;cbn[PC45EnableBindings.PC45EnableBindings.statements List.In];tauto)).
 change(TE.vtyp 8707%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in GT.
 have Same:LoCircuit.LoCircuit.value lo_assert_45_enable(ActualRegisterLane.ActualRegisterLane.lane_store view)X0TypeEnvironment.X0TypeEnvironment.canonical_types=LoCircuit.LoCircuit.value IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.enable_expression(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view).
 { unfold lo_assert_45_enable,IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.enable_expression. rewrite !value_binary.
   cbn[LoFirrtl.type_of_fexpr]. by rewrite CT canonical_guard AT GT. }
 rewrite Same in Enabled.
 have Active:is_zero(LoCircuit.LoCircuit.value IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.enable_expression(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))=false by rewrite(Some_inj Enabled).
 have Good:=Safe Active.
 have Value:Store.acc 8706%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { rewrite PCOriginalComparisonView.PCOriginalComparisonView.comparison_equation in Good|-*.
   case:(Store.acc 8601%num(ActualRegisterLane.ActualRegisterLane.lane_store view)==Store.acc 9020%num(ActualRegisterLane.ActualRegisterLane.lane_store view))in Good|-*;first reflexivity. discriminate Good. }
 unfold LoFormalVerification.LoFormalVerification.expr_true. fold X0TypeEnvironment.X0TypeEnvironment.canonical_types.
 split;first exact canonical_predicate.
 change(Some(Store.acc 8706%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=Some[::true]). by rewrite Value.
Qed.
Theorem actual_next choices inputs initial before after records(head:IMCPCJointHeadInterface.IMCPCJointHeadInterface.view choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before):
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (forall c,List.In c(IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells _ _ _ _ head) ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.observed_raw_compatibility choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before c) ->
 IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.observed_format choices inputs initial ->
 lo_assert_backend_wbu_checker_assert_52_45 choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after).
Proof.
 move=>Past Link Eval Compatible Formats.
 apply(asserted_from_value(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
 exact(IMCPCHeadOriginal45Observation.IMCPCHeadOriginal45Observation.actual_predicate choices inputs initial before after records head Past Link Eval Compatible Formats).
Qed.
Theorem original_at_point choices inputs initial current records:
 IMCPCHeadBankExecutionAssembly.IMCPCHeadBankExecutionAssembly.actual_joint_observation_infrastructure choices inputs initial ->
 IMCPCHeadBankExecutionAssembly.IMCPCHeadBankExecutionAssembly.initialize choices inputs initial ->lo_assumptions_along choices inputs ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 IMCWeakJointRFComponent.IMCWeakJointRFComponent.div_admissible choices inputs initial ->
 IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.observed_format choices inputs initial ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 lo_assert_backend_wbu_checker_assert_52_45 choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current).
Proof.
 move=>Infrastructure Init Along Domain Startup Div Formats History.
 destruct History as[reset_inputs inputs0 states view First Eval PrefixRun Trace|before after records Past Link Eval].
 - apply(asserted_from_value view). move=>Enabled.
   have Observed:=proj1(IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.enable_exact view)Enabled.
   have[Reset Valid]:=IMCPCHeadOriginal45Observation.IMCPCHeadOriginal45Observation.observed_fields view Observed.
   have Run:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)reset_inputs inputs0 states view First Eval PrefixRun Trace.
   have Zero:=IMCPCExpectedCursorQuietStep.IMCPCExpectedCursorQuietStep.checker_empty_valid_zero choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)_ _ Run(erefl None).
   change(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)in Zero.
   rewrite Valid in Zero. discriminate Zero.
 - have[head Compatible]:=Infrastructure Init Along Domain Startup Div(IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.supplies_component_boundary choices inputs initial Formats)before records Past.
   exact(actual_next choices inputs initial before after records head Past Link Eval Compatible Formats).
Qed.
End IMCOriginalPC45HeadAssertion.
