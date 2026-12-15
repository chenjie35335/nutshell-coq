From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFCapturedIMWord.
From NutProof Require IBFOffsetTwoNoFinish IBFWaitingPredictionValues IBFWaitingPredictionTypes IBFHalfwordPCContract PC39ArithmeticViews ActualSelectedNodeEquations TypeFlowCertificates IBFExtraWaitingPCSources IMCPCForceBirthSound.
Module IMCPCForceSequentialPrediction.













Definition targets:seq VarOrder.T:=[::51413%num;51414%num;51412%num].
Lemma certificate:TypeFlowCertificates.check_type_targets targets(Fuint 39)(TypeFlowCertificates.propagate_node_types IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.nodes(TypeFlowCertificates.frontier_type_table IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma data_type id:List.In id targets ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39.
Proof.
 move=>Member. apply(TypeFlowCertificates.checked_type_targets_sound IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.frontier IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.nodes targets(Fuint 39)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - apply List.Forall_forall. move=>[key typ]InFront. exact(IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.frontier_type view key typ InFront).
 - apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
   exact(ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.nodes IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.node_tags IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.node_pending).
 - exact certificate.
 - exact Member.
Qed.
Ltac typ:=apply IBFWaitingPredictionTypes.IBFWaitingPredictionTypes.field_type;cbn[IBFWaitingPredictionTypes.IBFWaitingPredictionTypes.targets List.In];tauto.
Ltac pending:=apply IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.node_pending;cbn[IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.nodes List.In];tauto.
Lemma extra_plus4:
 Store.acc 51413%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=low 39(LoFirrtl.addB_ext(Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4)).
Proof.
 have[TA Add]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 51415%num _
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,21)51415%num(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 51299%num)(@Econst VarOrder.T(Fuint 3)(from_nat 3 4)))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 have PCType:=IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.field_type view 51299%num(Fuint 39)ltac:(cbn[IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.fields List.In];tauto).
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add. rewrite PCType in TA,Add.
 have[_ Tail]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 51413%num _
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,22)51413%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 51415%num))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Tail. rewrite TA in Tail.
 have Size:size(Store.acc 51415%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=40 by rewrite Add ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 51413%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)(low(size(Store.acc 51415%num(ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 51415%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Tail.
 by rewrite Tail Size Add !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _(leqnn 39))(low_low _(erefl true:39<=40)).
Qed.
Lemma ordinary_sequential:
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc(ActualRegisterLane.ActualRegisterLane.lane_store view)=IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Ordinary.
 have Bit:=IBFHalfwordPCContract.IBFHalfwordPCContract.actual_compressed view.
 rewrite Ordinary /IBFHalfwordPCContract.IBFHalfwordPCContract.compressed IBFCapturedIMWord.IBFCapturedIMWord.extract_zero in Bit.
 unfold IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc,IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4,IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.instruction_increment,IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary.
 change([::false]=[::~~(low 2(Store.acc 51300%num(ActualRegisterLane.ActualRegisterLane.lane_store view))==ones 2)])in Bit.
 case Code:(low 2(Store.acc 51300%num(ActualRegisterLane.ActualRegisterLane.lane_store view))==ones 2)in Bit|-*;try discriminate Bit;reflexivity.
Qed.
Theorem actual_offset_two extra:
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2 ->
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 nth false(Store.acc 46500%num(ActualRegisterLane.ActualRegisterLane.lane_store view))1=false ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>State Offset Ordinary Branch Mask.
 have NoFinish:=IBFOffsetTwoNoFinish.IBFOffsetTwoNoFinish.actual_no_finish view Offset Ordinary Branch.
 have G0:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.compare_state view 51345%num 0(if extra then 1 else 0)(76,101)Logic.eq_refl Logic.eq_refl State.
 have G1:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.compare_state view 51363%num 1(if extra then 1 else 0)(76,123)Logic.eq_refl Logic.eq_refl State.
 have IdleCandidate:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(76,108)51443%num 51324%num 51445%num 51444%num 39 39 Logic.eq_refl Logic.eq_refl
 (IBFHalfwordPCContract.IBFHalfwordPCContract.increment_type view 51445%num ltac:(cbn[List.In];tauto))(IBFHalfwordPCContract.IBFHalfwordPCContract.increment_type view 51444%num ltac:(cbn[List.In];tauto))Logic.eq_refl Logic.eq_refl ltac:(by rewrite Ordinary).
 have ExtraCandidate:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(77,23)51412%num 51324%num 51414%num 51413%num 39 39 Logic.eq_refl Logic.eq_refl
 (data_type 51414%num ltac:(cbn[targets List.In];tauto))(data_type 51413%num ltac:(cbn[targets List.In];tauto))Logic.eq_refl Logic.eq_refl ltac:(by rewrite Ordinary).
 have InputType:=IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.frontier_type view 46564%num(Fuint 39)ltac:(cbn[IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.frontier List.In];tauto).
 have Idle:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(76,109)51357%num 51410%num 46564%num 51443%num 39 39 Logic.eq_refl Logic.eq_refl InputType (IBFHalfwordPCContract.IBFHalfwordPCContract.increment_type view 51443%num ltac:(cbn[List.In];tauto))Logic.eq_refl Logic.eq_refl ltac:(by rewrite NoFinish).
 have Extra:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(77,24)51372%num 51410%num 46564%num 51412%num 39 39 Logic.eq_refl Logic.eq_refl InputType(data_type 51412%num ltac:(cbn[targets List.In];tauto))Logic.eq_refl Logic.eq_refl ltac:(by rewrite NoFinish).
 have V1:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51356%num 51363%num 51372%num 51371%num ltac:(pending)ltac:(typ)ltac:(typ).
 have V0:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51340%num 51345%num 51357%num 51356%num ltac:(pending)ltac:(typ)ltac:(typ).
 rewrite(IBFWaitingPredictionValues.IBFWaitingPredictionValues.unmasked_prediction view Mask)V0 G0.
 destruct extra.
 - rewrite V1 G1 Extra ExtraCandidate extra_plus4 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _(leqnn 39)). reflexivity.
 - rewrite Idle IdleCandidate(IBFHalfwordPCContract.IBFHalfwordPCContract.advance4 view) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _(leqnn 39)).
   unfold IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4. rewrite(IBFHalfwordPCContract.IBFHalfwordPCContract.normal_first_pc view State Mask).
   apply PC39ArithmeticViews.PC39ArithmeticViews.low39_add_ext. by rewrite low_low.
Qed.
End Actual.
Theorem actual_prediction choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices current) ->IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.force_shape(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices current) ->
 Store.acc 51298%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices current)=IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices current).
Proof.
 move=>Run Domain Fire[Ordinary[State[Offset[Branch Force]]]].
 have[_[_[_[Mask _]]]]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole current records Run Fire.
 destruct State as[Idle|Extra].
 - exact(actual_offset_two(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)false Idle Offset Ordinary Branch Mask).
 - exact(actual_offset_two(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)true Extra Offset Ordinary Branch Mask).
Qed.
Print Assumptions actual_prediction.
End IMCPCForceSequentialPrediction.
