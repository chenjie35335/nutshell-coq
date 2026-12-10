From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCJointHeadInterface IMPCExpectedCursorQuietStep PCOriginalComparisonView PC45ObservedFormatBoundary PipelineResetCoherence IMStrictLinkedCheckerWindow.
Module IMPCHeadOriginal45Observation.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module Head:=IMPCJointHeadInterface.IMPCJointHeadInterface.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module X:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Enable:=PC45ActualEnable.PC45ActualEnable.
Module Format:=PC45ObservedFormatBoundary.PC45ObservedFormatBoundary.
Module Comparison:=PCOriginalComparisonView.PCOriginalComparisonView.
Module Window:=IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.
Module Linked:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.
Module Quiet:=IMPCExpectedCursorQuietStep.IMPCExpectedCursorQuietStep.
Module W:=IMWeakPCFrontier.IMWeakPCFrontier.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Lemma observed_fields {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Format.observation view ->is_zero(Store.acc 1297%num(A.lane_store view))=true /\is_zero(Store.acc 9772%num(A.lane_store view))=false.
Proof.
 move=>[Valid Reset]. split.
 - have Same: [::is_zero(Store.acc 1297%num(A.lane_store view))]=[::true] by rewrite -(Enable.reset_test view);exact Reset.
   by injection Same.
 - have E0:=A.lane_reference_connection view 9772%num 8900%num 1 ltac:(apply PC45EnableBindings.PC45EnableBindings.pending;cbn[PC45EnableBindings.PC45EnableBindings.statements List.In];tauto)ltac:(apply Enable.field_type;cbn[Enable.fields List.In];tauto).
   have E1:=A.lane_reference_connection view 8900%num 8603%num 1 ltac:(apply PC45EnableBindings.PC45EnableBindings.pending;cbn[PC45EnableBindings.PC45EnableBindings.statements List.In];tauto)ltac:(apply Enable.field_type;cbn[Enable.fields List.In];tauto).
   by rewrite E0 E1 Valid;reflexivity.
Qed.
Theorem actual_predicate choices inputs initial before after records
 (joint:Head.view choices initial(Prefix.samples inputs)before):
 S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 (forall c,List.In c(Head.cells _ _ _ _ joint) ->J.observed_raw_compatibility choices initial(Prefix.samples inputs)before c) ->
 Format.observed_format choices inputs initial ->
 is_zero(C.value Format.enable_expression(A.lane_store(P.actual choices after))(V.view_types(P.actual choices after)))=false ->
 is_zero(Store.acc 8706%num(A.lane_store(P.actual choices after)))=false.
Proof.
 move=>Past Link Eval Compatible Formats Enabled.
 have Observed:=proj1(Format.enable_exact(P.actual choices after))Enabled.
 have[Reset Valid]:=observed_fields(P.actual choices after)Observed.
 have Future:=S.next choices initial(Prefix.samples inputs)before after records Past Link Eval.
 have[owner Checker]:exists owner,T.checker_token(P.tokens choices after)=Some owner.
 { case Token:(T.checker_token(P.tokens choices after))=>[owner|];first by exists owner.
   have Empty:=Quiet.checker_empty_valid_zero choices initial(Prefix.samples inputs)after _ Future Token.
   rewrite Valid in Empty. discriminate Empty. }
 have WBReset:is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before)))=true.
 { move:Checker. rewrite(Window.checker_tokens _ _ _ _ _ Link).
   case Z:(is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before))));first by intros.
   discriminate. }
 have WB:T.wb_token(P.tokens choices before)=Some owner by move:Checker;rewrite(Window.checker_tokens _ _ _ _ _ Link)WBReset.
 have Core:is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true.
 { have[_ Same]:=@PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(F.Cycle(P.cycle choices before))(P.previous choices before)(P.inputs choices before)(P.states choices before)(P.actual choices before).
   by rewrite -Same. }
 have Demand:J.wb_observed choices initial(Prefix.samples inputs)before owner.
 { exists after. eexists. exact(conj Future(conj Link(conj Checker Reset))). }
 have OwnerPC:=Head.observed_writeback_pc choices initial(Prefix.samples inputs)before joint owner Core WB Demand Compatible.
 have RefMatch:=Head.expected_reference _ _ _ _ joint.
 have Frontier:W.low_frontier(P.actual choices before)(P.tokens choices before).
 { move=>other Slot. rewrite OwnerPC. exact RefMatch. }
 have Canonical:=Formats after _ Future Observed.
 have[rv[Store State]]:=Linked.next_view choices initial(Prefix.samples inputs)before after Link.
 have CanonicalRV:W.canonical39(Store.acc 14718%num(A.lane_store rv))by rewrite Store;exact Canonical.
 have Predicate:=proj2(Comparison.actual_predicate_iff_canonical choices(F.Cycle(P.cycle choices before))(F.Cycle(P.cycle choices before).+1)(P.previous choices before)(P.inputs choices before)(P.states choices before)(P.inputs choices after)(P.states choices after)(P.actual choices before)rv(P.tokens choices before)owner Frontier WB)CanonicalRV.
 by rewrite Store in Predicate.
Qed.
Lemma original_predicate_value {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 C.value(@Eref VarOrder.T 8706%num)(A.lane_store view)(V.view_types view)=Store.acc 8706%num(A.lane_store view).
Proof. exact(X.value_ref _ _ _).
Qed.
Theorem actual_original_predicate choices inputs initial before after records
 (joint:Head.view choices initial(Prefix.samples inputs)before):
 S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 (forall c,List.In c(Head.cells _ _ _ _ joint) ->J.observed_raw_compatibility choices initial(Prefix.samples inputs)before c) ->
 Format.observed_format choices inputs initial ->
 is_zero(C.value Format.enable_expression(A.lane_store(P.actual choices after))(V.view_types(P.actual choices after)))=false ->
 is_zero(C.value(@Eref VarOrder.T 8706%num)(A.lane_store(P.actual choices after))(V.view_types(P.actual choices after)))=false.
Proof.
 move=>Past Link Eval Compatible Formats Enabled.
 rewrite original_predicate_value.
 exact(actual_predicate choices inputs initial before after records joint Past Link Eval Compatible Formats Enabled).
Qed.
End IMPCHeadOriginal45Observation.
