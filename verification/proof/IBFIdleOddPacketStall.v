From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFIdleOddNoValid IBFIdleOddStateStep IBFExtraOffsetTwoAdvance IBFWaitingTwoInputHold IBFWaitingConsumeTypes IBFFragmentControlTypes IBF101ProtocolBindings DUTIBFControlFields DUTIBFIdleSelection DUTIBFInputTypes IBFIdleRetainedNoForcePCStep ImmediatePayloadNodeSemantics ReferenceImmediateMuxSemantics.
Module IBFIdleOddPacketStall.














Definition nodes:=take 48 IBFExtraOffsetTwoAdvance.IBFExtraOffsetTwoAdvance.nodes.
Lemma special_certificate a b c d e f r:
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51400%num(Fuint 1)[::false](ValueFlowCertificates.ValueFlowCertificates.run_value_flow(IBFIdleOddNoValid.IBFIdleOddNoValid.front a b c d e f r[::true])nodes) &&
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51396%num(Fuint 1)[::false](ValueFlowCertificates.ValueFlowCertificates.run_value_flow(IBFIdleOddNoValid.IBFIdleOddNoValid.front a b c d e f r[::true])nodes)=true.
Proof. destruct a,b,c,d,e,f,r;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof.
 have Cut:forall n xs,List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))xs ->
 List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))(take n xs).
 { intro n. induction n as[|n IH];move=>xs Facts;first by rewrite take0;constructor.
   destruct xs as[|x xs];first constructor.
   cbn[take]. inversion Facts;subst. constructor;first assumption.
   apply IH. assumption. }
 exact(Cut 48 IBFExtraOffsetTwoAdvance.IBFExtraOffsetTwoAdvance.nodes(IBFExtraOffsetTwoAdvance.IBFExtraOffsetTwoAdvance.equations view)).
Qed.
Ltac typ:=first[apply IBFFragmentControlTypes.IBFFragmentControlTypes.field_type;cbn[IBFFragmentControlTypes.IBFFragmentControlTypes.targets List.In];tauto|apply IBFWaitingConsumeTypes.IBFWaitingConsumeTypes.field_type;cbn[IBFWaitingConsumeTypes.IBFWaitingConsumeTypes.targets List.In];tauto].
Ltac pending:=apply IBFFragmentControlTypes.IBFFragmentControlTypes.control_equation_pending;cbn[IBFFragmentControlTypes.IBFFragmentControlTypes.control_equation_statements List.In];tauto.
Lemma idle_offset:
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 ->
 Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 2 0(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>State.
 have[_ Guard]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51549%num _
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(75,112)51549%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 51294%num)(@Econst VarOrder.T(Fuint 2)[::false;false]))(erefl _)(erefl true))(erefl true).
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard.
 rewrite(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State in Guard.
 change(Store.acc 51549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Guard.
 have[ExtractType Extract]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::] _ _ 51548%num 46566%num 2 0
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(75,113)51548%num(@Eprim_unop VarOrder.T(Uextr 2 0)(@Eref VarOrder.T 46566%num))(erefl _)(erefl true)).
 have Mux:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(75,115)51406%num 51549%num 51548%num 51292%num 3(erefl _)(erefl true)ExtractType(DUTIBFInputTypes.DUTIBFInputTypes.field_type view 51292%num(Fuint 3)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto))ltac:(by rewrite Guard).
 have Actual:Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 2 0(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite Mux Extract. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_extract 2 0 _). }
 exact Actual.
Qed.
Lemma raw_odd:
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 ->
 lsb(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->lsb(Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>State Odd. rewrite(idle_offset State)IBFIdleRetainedNoForcePCStep.IBFIdleRetainedNoForcePCStep.low_three.
 by case Word:(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>[|bit tail]in Odd|-*.
Qed.
Lemma special_zero:
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 ->
 lsb(Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 51400%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 51396%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>State Odd Input.
 have[OffsetType[ow[OV OS]]]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(75,115)51406%num _ (erefl _)(erefl true).
 have OffsetWidth:size(Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3.
 { rewrite OS -OffsetType(IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 51406%num(Fuint 3)ltac:(cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto))ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have[RVCType[rw[RV RS]]]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,7)51324%num _ (erefl _)(erefl true).
 have RVCWidth:size(Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
 { rewrite RS -RVCType(IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 51324%num(Fuint 1)ltac:(cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto))ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have Pending:=DUTIBFControlFields.DUTIBFControlFields.connection_pending 15631 46500%num 46499%num ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto).
 have[bw[BV BS]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 46500%num(@Eref VarOrder.T 46499%num)Pending.
 have BranchWidth:size(Store.acc 46500%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 4.
 { rewrite BS(IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 46500%num(Fuint 4)ltac:(cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto))ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have[a[b Offset]]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_odd_three _ OffsetWidth Odd.
 have[c[d[e[f Branch]]]]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_four _ BranchWidth.
 have[r RVC]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ RVCWidth.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(IBFIdleOddNoValid.IBFIdleOddNoValid.front a b c d e f r[::true]).
 { unfold IBFIdleOddNoValid.IBFIdleOddNoValid.front. repeat constructor.
   - exact(IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 51406%num(Fuint 3)ltac:(cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)).
   - exact Offset.
   - exact(IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 51294%num(Fuint 2)ltac:(cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)).
   - exact State.
   - exact(IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 46500%num(Fuint 4)ltac:(cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)).
   - exact Branch.
   - exact(IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 51324%num(Fuint 1)ltac:(cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)).
   - exact RVC.
   - exact(IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 46570%num(Fuint 1)ltac:(cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)).
   - exact Input. }
 have /andP[Cert0 Cert1]:=special_certificate a b c d e f r.
 split.
 - exact(proj2(NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::]_ _ Front equations Cert0)).
 - exact(proj2(NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::]_ _ Front equations Cert1)).
Qed.
Theorem actual_ready_false:
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 ->
 lsb(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 46318%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>State RawOdd Input Mask. have Odd:=raw_odd State RawOdd.
 have[Special Jump]:=special_zero State Odd Input.
 have Both:=IBFWaitingTwoInputHold.IBFWaitingTwoInputHold.bor_false view 51463%num 51400%num 51396%num(76,80)(erefl _)(erefl true)ltac:(typ)ltac:(typ)Special Jump.
 have Mode:=IBFWaitingTwoInputHold.IBFWaitingTwoInputHold.band_false view 51462%num 51464%num 51463%num(76,81)false(erefl _)(erefl true)ltac:(typ)ltac:(typ)Both.
 have IV:=IBFWaitingTwoInputHold.IBFWaitingTwoInputHold.band_false view 51461%num 51462%num 46570%num(76,82)true(erefl _)(erefl true)ltac:(typ)ltac:(typ)Mode.
 have Load:=IBFWaitingTwoInputHold.IBFWaitingTwoInputHold.band_false view 51312%num 51461%num 51460%num(76,83)true(erefl _)(erefl true)ltac:(typ)ltac:(typ)IV.
 have Out:=IBFIdleOddNoValid.IBFIdleOddNoValid.actual_idle_odd_no_valid view State Odd Mask.
 have OutPort:=IBFIdleOddStateStep.IBFIdleOddStateStep.connected_value view 9979 46226%num 51301%num 1 ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 rewrite Out in OutPort.
 have Fire:=IBFWaitingTwoInputHold.IBFWaitingTwoInputHold.band_false view 51317%num 46490%num 46226%num(77,106)false(erefl _)(erefl true)ltac:(typ)ltac:(typ)OutPort.
 have Consume:=IBFWaitingTwoInputHold.IBFWaitingTwoInputHold.band_false view 51314%num 51317%num 51316%num(77,108)true(erefl _)(erefl true)ltac:(typ)ltac:(typ)Fire.
 have[_ Empty]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 51315%num _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,105)51315%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 46570%num)(@Econst VarOrder.T(Fuint 1)[::false]))(erefl _)(erefl true))(erefl true).
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Empty. cbn[LoFirrtl.type_of_fexpr]in Empty. rewrite(IBFFragmentControlTypes.IBFFragmentControlTypes.field_type view 46570%num ltac:(cbn[IBFFragmentControlTypes.IBFFragmentControlTypes.targets List.In];tauto))Input in Empty.
 change(Store.acc 51315%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Empty.
 have Front:=IBFWaitingTwoInputHold.IBFWaitingTwoInputHold.bor_false view 51313%num 51315%num 51314%num(77,109)(erefl _)(erefl true)ltac:(typ)ltac:(typ)Empty Consume.
 have Last:=IBFWaitingTwoInputHold.IBFWaitingTwoInputHold.bor_false view 51302%num 51313%num 51312%num(77,110)(erefl _)(erefl true)ltac:(typ)ltac:(typ)Front Load.
 rewrite(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46318%num 46317%num 1 ltac:(pending)ltac:(typ))
 (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46317%num 51302%num 1 ltac:(pending)ltac:(typ))Last. reflexivity.
Qed.
End Actual.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 2 0 ->
 lsb(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 Store.acc 46318%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] /\Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 0.
Proof.
 move=>State Odd Input Mask. split;first exact(actual_ready_false before State Odd Input Mask).
 exact(proj1(IBFIdleOddStateStep.IBFIdleOddStateStep.actual_two_view_recovery choices _ _ _ _ _ _ _ before after State(raw_odd before State Odd)Mask)).
Qed.
Print Assumptions actual_two_views.
End IBFIdleOddPacketStall.
