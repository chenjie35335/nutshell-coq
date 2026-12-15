From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets LoExpressionFacts.
From NutProof Require IBFIdleOddNoValid IMCCaptureControlFacts IBFExtraTwoInverseStep IBFOffsetTwoActualReady ReferenceImmediateMuxSemantics IBF101ProtocolBindings DUTIBFControlFields.
Module IMCCaptureClassification.








Definition nodes:=IBFIdleOddNoValid.IBFIdleOddNoValid.nodes.
Definition front(extra compressed e0 e1 e2 b0 b1 b2 b3:bool)(valid:bits):=[::
 (51406%num,(Fuint 3,[::e0;e1;e2]));(51294%num,(Fuint 2,from_nat 2(if extra then 1 else 0)));
 (46500%num,(Fuint 4,[::b0;b1;b2;b3]));(51324%num,(Fuint 1,[::compressed]));(46570%num,(Fuint 1,valid))].
Definition allowed(e0 e1 e2:bool):=([::e0;e1;e2]==from_nat 3 0)||([::e0;e1;e2]==from_nat 3 2)||([::e0;e1;e2]==from_nat 3 4)||([::e0;e1;e2]==from_nat 3 6).
Lemma certificate extra compressed e0 e1 e2 b0 b1 b2 b3 valid:
 allowed e0 e1 e2 || NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51342%num(Fuint 1)[::false](ValueFlowCertificates.ValueFlowCertificates.run_value_flow(front extra compressed e0 e1 e2 b0 b1 b2 b3 valid)nodes)=true.
Proof. destruct extra,compressed,e0,e1,e2,b0,b1,b2,b3;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem can_false_invalid:
 TE.vtyp 51342%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->Store.acc 51342%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc 51301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>CanType CanValue Flush.
 have[_ Gate]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51334%num _
   (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,100) _ _ (erefl _)(erefl true))(erefl true).
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Gate.
 cbn[LoFirrtl.type_of_fexpr]in Gate.
 rewrite(DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Flush in Gate.
 change(Store.acc 51334%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Gate.
 have[ValidType[word[Value Sink]]]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,82)51320%num(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51342%num))(erefl _)(erefl true).
 have Cond:LoFormalExpr.LoFormalExpr.formal_value_at choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51320%num)[::0](@Eref VarOrder.T 51334%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some[::true] by exact(f_equal Some Gate).
 have Defined:=LoFormalExpr.LoFormalExpr.true_validif_value choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51320%num)[::](@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51342%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)[::true](Store.acc 51342%num(ActualRegisterLane.ActualRegisterLane.lane_store view))Cond Logic.eq_refl Logic.eq_refl.
 change(LoFormalExpr.LoFormalExpr.formal_value choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51320%num)(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51342%num))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some(Store.acc 51342%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Defined.
 rewrite Defined in Value. have Same:=Some_inj Value.
 cbn[LoFirrtl.type_of_fexpr]in ValidType,Sink. rewrite CanType in ValidType,Sink.
 have Zero20:Store.acc 51320%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite Sink -Same CanValue.
 have[AliasType Alias]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51319%num _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,103) _ _ (erefl _)(erefl true))(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Alias. cbn[LoFirrtl.type_of_fexpr]in AliasType,Alias. rewrite ValidType in AliasType,Alias.
 have Zero19:Store.acc 51319%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite Alias Zero20.
 have[_ Output]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51301%num _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,104) _ _ (erefl _)(erefl true))(erefl true).
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Output. cbn[LoFirrtl.type_of_fexpr]in Output.
 rewrite(IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 46570%num(Fuint 1)ltac:(cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto))AliasType Zero19 in Output.
 cbn[LoFirrtl.ebinop_op Nat.max Nat.sub]in Output. rewrite ?zext0 in Output.
 rewrite Output maxnn. case:(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>[|bit tail];first reflexivity.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low andB_cons low_cons low0. destruct bit;reflexivity.
Qed.
Theorem actual_allowed extra compressed:
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::compressed] ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 \/
 Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2 \/Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 4 \/Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 6.
Proof.
 move=>State Ordinary Mask Valid.
 have ET:=IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 51406%num(Fuint 3)ltac:(cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto).
 have EW:=IBFExtraTwoInverseStep.IBFExtraTwoInverseStep.node_size view 51406%num _(75,115)3 Logic.eq_refl Logic.eq_refl ET.
 have[e0[e1[e2 Effective]]]:=IBFOffsetTwoActualReady.IBFOffsetTwoActualReady.shape_three _ EW.
 have Branch:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46500%num 46499%num 4
 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)
 ltac:(apply IBF101ProtocolBindings.IBF101ProtocolBindings.field_type;cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto).
 have BW:size(Store.acc 46500%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=4 by rewrite Branch ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[b0[b1[b2[b3 BranchWord]]]]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_four _ BW.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(front extra compressed e0 e1 e2 b0 b1 b2 b3(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 { unfold front. repeat constructor.
   - exact ET.
   - exact Effective.
   - exact(IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 51294%num(Fuint 2)ltac:(cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)).
   - exact State.
   - exact(IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 46500%num(Fuint 4)ltac:(cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)).
   - exact BranchWord.
   - exact(IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 51324%num(Fuint 1)ltac:(cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)).
   - exact Ordinary.
   - exact(IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 46570%num(Fuint 1)ltac:(cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)). }
 have/orP[Allowed|Invalid]:=certificate extra compressed e0 e1 e2 b0 b1 b2 b3(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 - have/orP[/orP[/orP[Zero|Two]|Four]|Six]:=Allowed;[left|right;left|right;right;left|right;right;right];rewrite Effective;by apply/eqP.
 - have[CanType CanValue]:=NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ 51342%num(Fuint 1)[::false]choices phase[::]_ _ Front(IBFIdleOddNoValid.IBFIdleOddNoValid.equations view)Invalid.
   have NoValid:=can_false_invalid CanType CanValue Mask.
   have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46226%num 51301%num 1
    ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)
    ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
   rewrite Valid NoValid in Alias. discriminate Alias.
Qed.
End Actual.
Theorem actual_capture_cases choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)) ->
 let store:=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)in
 Store.acc 51294%num store=from_nat 2 2 \/Store.acc 51294%num store=from_nat 2 3 \/
 exists extra,Store.acc 51294%num store=from_nat 2(if extra then 1 else 0) /\
 (Store.acc 51406%num store=from_nat 3 0 \/Store.acc 51406%num store=from_nat 3 2 \/Store.acc 51406%num store=from_nat 3 4 \/Store.acc 51406%num store=from_nat 3 6).
Proof.
 move=>Run Capture.
 have[Valid[_[_[Mask _]]]]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole current records Run Capture.
 have Ordinary:=IBFHalfwordPCContract.IBFHalfwordPCContract.actual_compressed(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current).
 have Width:=IBFExtraTwoInverseStep.IBFExtraTwoInverseStep.state_size choices initial whole current records Run.
 have Shape:exists s0 s1,Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::s0;s1].
 { destruct(Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))as[|s0[|s1[|s2 rest]]];cbn in Width;try discriminate Width. exists s0,s1. reflexivity. }
 destruct Shape as[s0[s1 State]]. destruct s0,s1.
 - right;left;exact State.
 - right;right;exists true. split;first exact State. exact(actual_allowed(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)true _ State Ordinary Mask Valid).
 - left;exact State.
 - right;right;exists false. split;first exact State. exact(actual_allowed(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)false _ State Ordinary Mask Valid).
Qed.
Print Assumptions actual_capture_cases.
End IMCCaptureClassification.
