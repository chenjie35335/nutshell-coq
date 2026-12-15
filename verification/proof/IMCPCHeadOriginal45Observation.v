From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCJointHeadInterface IMCPCExpectedCursorQuietStep PCOriginalComparisonView IMCPC45ObservedFormatBoundary PipelineResetCoherence IMStrictLinkedCheckerWindow.
Module IMCPCHeadOriginal45Observation.





















Lemma observed_fields {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 NutProof.IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.observation view ->is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>[Valid Reset]. split.
 - have Same: [::is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))]=[::true] by rewrite -(NutProof.PC45ActualEnable.PC45ActualEnable.reset_test view);exact Reset.
   by injection Same.
 - have E0:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 9772%num 8900%num 1 ltac:(apply PC45EnableBindings.PC45EnableBindings.pending;cbn[PC45EnableBindings.PC45EnableBindings.statements List.In];tauto)ltac:(apply NutProof.PC45ActualEnable.PC45ActualEnable.field_type;cbn[NutProof.PC45ActualEnable.PC45ActualEnable.fields List.In];tauto).
   have E1:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8900%num 8603%num 1 ltac:(apply PC45EnableBindings.PC45EnableBindings.pending;cbn[PC45EnableBindings.PC45EnableBindings.statements List.In];tauto)ltac:(apply NutProof.PC45ActualEnable.PC45ActualEnable.field_type;cbn[NutProof.PC45ActualEnable.PC45ActualEnable.fields List.In];tauto).
   by rewrite E0 E1 Valid;reflexivity.
Qed.
Theorem actual_predicate choices inputs initial before after records
 (joint:NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.view choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before):
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (forall c,List.In c(NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells _ _ _ _ joint) ->NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.observed_raw_compatibility choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before c) ->
 NutProof.IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.observed_format choices inputs initial ->
 is_zero(firrtl.LoCircuit.LoCircuit.value NutProof.IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.enable_expression(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->
 is_zero(Store.acc 8706%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false.
Proof.
 move=>Past Link Eval Compatible Formats Enabled.
 have Observed:=proj1(NutProof.IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.enable_exact(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))Enabled.
 have[Reset Valid]:=observed_fields(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)Observed.
 have Future:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Eval.
 have[owner Checker]:exists owner,NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=Some owner.
 { case Token:(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after))=>[owner|];first by exists owner.
   have Empty:=NutProof.IMCPCExpectedCursorQuietStep.IMCPCExpectedCursorQuietStep.checker_empty_valid_zero choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after _ Future Token.
   rewrite Valid in Empty. discriminate Empty. }
 have WBReset:is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
 { move:Checker. rewrite(NutProof.IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.checker_tokens _ _ _ _ _ Link).
   case Z:(is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))));first by intros.
   discriminate. }
 have WB:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner by move:Checker;rewrite(NutProof.IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.checker_tokens _ _ _ _ _ Link)WBReset.
 have Core:is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
 { have[_ Same]:=@PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before).
   by rewrite -Same. }
 have Demand:NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before owner.
 { exists after. eexists. exact(conj Future(conj Link(conj Checker Reset))). }
 have OwnerPC:=NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.observed_writeback_pc choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before joint owner Core WB Demand Compatible.
 have RefMatch:=NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected_reference _ _ _ _ joint.
 have Frontier:NutProof.IMWeakPCFrontier.IMWeakPCFrontier.low_frontier(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before).
 { move=>other Slot. rewrite OwnerPC. exact RefMatch. }
 have Canonical:=Formats after _ Future Observed.
 have[rv[Store State]]:=NutProof.IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have CanonicalRV:NutProof.IMWeakPCFrontier.IMWeakPCFrontier.canonical39(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store rv))by rewrite Store;exact Canonical.
 have Predicate:=proj2(NutProof.PCOriginalComparisonView.PCOriginalComparisonView.actual_predicate_iff_canonical choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before).+1)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)rv(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)owner Frontier WB)CanonicalRV.
 by rewrite Store in Predicate.
Qed.
Lemma original_predicate_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 firrtl.LoCircuit.LoCircuit.value(@Eref VarOrder.T 8706%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Store.acc 8706%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof. exact(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref _ _ _).
Qed.
Theorem actual_original_predicate choices inputs initial before after records
 (joint:NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.view choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before):
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (forall c,List.In c(NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells _ _ _ _ joint) ->NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.observed_raw_compatibility choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before c) ->
 NutProof.IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.observed_format choices inputs initial ->
 is_zero(firrtl.LoCircuit.LoCircuit.value NutProof.IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.enable_expression(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->
 is_zero(firrtl.LoCircuit.LoCircuit.value(@Eref VarOrder.T 8706%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false.
Proof.
 move=>Past Link Eval Compatible Formats Enabled.
 rewrite original_predicate_value.
 exact(actual_predicate choices inputs initial before after records joint Past Link Eval Compatible Formats Enabled).
Qed.
End IMCPCHeadOriginal45Observation.
