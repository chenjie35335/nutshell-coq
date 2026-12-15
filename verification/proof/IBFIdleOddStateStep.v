From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFIdleOddNoValid DUTIBFIdleTransition DUTIBFStateBindings DUTIBFStateInitialization IBFRedirectStateCancellation.
Module IBFIdleOddStateStep.










Definition front a b c d e f r iv ready:seq(VarOrder.T*(fgtyp*bits)):=
 [::(51294%num,(Fuint 2,[::false;false]));(51406%num,(Fuint 3,[::true;a;b]));
 (51324%num,(Fuint 1,[::r]));(46500%num,(Fuint 4,[::c;d;e;f]));
 (46570%num,(Fuint 1,[::iv]));(46226%num,(Fuint 1,[::false]));
 (46490%num,(Fuint 1,[::ready]));(46488%num,(Fuint 1,[::false]))].
Lemma certificate a b c d e f r iv ready:
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51293%num(Fuint 2)[::false;false](NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow(front a b c d e f r iv ready)NutProof.DUTIBFIdleTransition.DUTIBFIdleTransition.nodes)=true.
Proof. destruct a,b,c,d,e,f,r,iv,ready;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem control_fields a b c d e f r iv ready:
 NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(front a b c d e f r iv ready) ->
 TE.vtyp 51293%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false].
Proof. move=>Front. exact(NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::] _ _ Front(NutProof.DUTIBFIdleTransition.DUTIBFIdleTransition.equations view)(certificate a b c d e f r iv ready)). Qed.
Lemma connected_value position sink source width:
 List.In(position,(sink,source))DUTIBFControlFields.DUTIBFControlFields.connections ->
 TE.vtyp sink(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint width)(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Member Typ.
 have Pending:=DUTIBFControlFields.DUTIBFControlFields.connection_pending position sink source Member.
 have[word[Eval Sink]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view sink(@Eref VarOrder.T source)Pending.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(@Eref VarOrder.T source)choices phase[::] _ _ _ (erefl true))in Eval.
 have Equal:=Some_inj Eval. by rewrite Sink -Equal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Typ.
Qed.
Theorem actual_odd_control:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false] ->
 lsb(Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false].
Proof.
 move=>State Odd Flush.
 have[OT[ow[OV OS]]]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(75,115)51406%num _ (erefl _)(erefl true).
 have OW:size(Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3.
 { by rewrite OS -OT(NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 51406%num(Fuint 3)ltac:(cbn[NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto))NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have[RT[rw[RV RS]]]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,7)51324%num _ (erefl _)(erefl true).
 have RW:size(Store.acc 51324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
 { by rewrite RS -RT(NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 51324%num(Fuint 1)ltac:(cbn[NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto))NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have Branch:=connected_value 15631 46500%num 46499%num 4 ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)(NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 46500%num(Fuint 4)ltac:(cbn[NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)).
 have Input:=connected_value 15596 46570%num 46569%num 1 ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)(NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 46570%num(Fuint 1)ltac:(cbn[NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)).
 have Ready:=connected_value 15636 46490%num 46489%num 1 ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)(DUTIBFControlFields.DUTIBFControlFields.field_type view 46490%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
 have BW:size(Store.acc 46500%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 4 by rewrite Branch NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have IW:size(Store.acc 46570%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Input NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have QW:size(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Ready NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[a[b Offset]]:=NutProof.IBFIdleOddNoValid.IBFIdleOddNoValid.shape_odd_three _ OW Odd.
 have[c[d[e[f Br]]]]:=NutProof.IBFIdleOddNoValid.IBFIdleOddNoValid.shape_four _ BW.
 have[r RVC]:=NutProof.IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ RW.
 have[iv IV]:=NutProof.IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ IW.
 have[ready QR]:=NutProof.IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ QW.
 have Output:=connected_value 9979 46226%num 51301%num 1 ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)(DUTIBFControlFields.DUTIBFControlFields.field_type view 46226%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
 rewrite(NutProof.IBFIdleOddNoValid.IBFIdleOddNoValid.actual_idle_odd_no_valid view State Odd Flush)in Output.
 have Front:NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(front a b c d e f r iv ready).
 { unfold front. repeat constructor.
   - exact(NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 51294%num(Fuint 2)ltac:(cbn[NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)).
   - exact State.
   - exact(NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 51406%num(Fuint 3)ltac:(cbn[NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)).
   - exact Offset.
   - exact(NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 51324%num(Fuint 1)ltac:(cbn[NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)).
   - exact RVC.
   - exact(NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 46500%num(Fuint 4)ltac:(cbn[NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)).
   - exact Br.
   - exact(NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 46570%num(Fuint 1)ltac:(cbn[NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)).
   - exact IV.
   - exact(DUTIBFControlFields.DUTIBFControlFields.field_type view 46226%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
   - exact Output.
   - exact(DUTIBFControlFields.DUTIBFControlFields.field_type view 46490%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
   - exact QR.
   - exact(DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
   - exact Flush. }
 exact(proj2(control_fields a b c d e f r iv ready Front)).
Qed.
Theorem next_idle_from_control:
 Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false] ->
 Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false;false].
Proof.
 move=>Control.
 have ControlType:=IBFRedirectStateCancellation.IBFRedirectStateCancellation.control_type view 51293%num ltac:(cbn[IBFRedirectStateCancellation.IBFRedirectStateCancellation.targets List.In];tauto).
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51294%num 2 46572%num NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_reg_member NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_before NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51294%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value.
 unfold NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body in Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ControlType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Control in Value.
 change(Some(if ~~is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then [::false;false] else [::false;false])=Some word)in Value.
 rewrite if_same in Value. inversion Value;subst word. exact Next.
Qed.
Theorem actual_odd_next_idle:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false] ->
 lsb(Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false;false].
Proof. move=>State Odd Flush. exact(next_idle_from_control(actual_odd_control State Odd Flush)). Qed.
End Actual.
Theorem actual_two_view_recovery choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false;false] ->
 lsb(Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false;false] /\
 (Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false] ->
   lsb(Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false \/
   Store.acc 51301%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false]).
Proof.
 move=>State Odd Flush.
 have Next:=actual_odd_next_idle before State Odd Flush.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 51294%num 2 46572%num NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after DUTIBFStateInitialization.DUTIBFStateInitialization.pending_frame.
 have Idle:Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false;false] by rewrite Carry Next.
 split;first exact Idle.
 move=>AfterFlush. case Parity:(lsb(Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))).
 - right. exact(NutProof.IBFIdleOddNoValid.IBFIdleOddNoValid.actual_idle_odd_no_valid after Idle Parity AfterFlush).
 - left. reflexivity.
Qed.
Print Assumptions actual_odd_next_idle.
End IBFIdleOddStateStep.
