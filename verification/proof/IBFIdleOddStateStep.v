From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFIdleOddNoValid DUTIBFIdleTransition DUTIBFStateBindings DUTIBFStateInitialization IBFRedirectStateCancellation.
Module IBFIdleOddStateStep.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module D:=DUTIBFIdleTransition.DUTIBFIdleTransition.
Module F:=ValueFlowCertificates.ValueFlowCertificates.
Module T:=ValueFlowTypedTargets.ValueFlowTypedTargets.
Module I:=IBFIdleOddNoValid.IBFIdleOddNoValid.
Module B:=IBF101ProtocolBindings.IBF101ProtocolBindings.
Module SB:=DUTIBFStateBindings.DUTIBFStateBindings.
Definition front a b c d e f r iv ready:seq(VarOrder.T*(fgtyp*bits)):=
 [::(51294%num,(Fuint 2,[::false;false]));(51406%num,(Fuint 3,[::true;a;b]));
 (51324%num,(Fuint 1,[::r]));(46500%num,(Fuint 4,[::c;d;e;f]));
 (46570%num,(Fuint 1,[::iv]));(46226%num,(Fuint 1,[::false]));
 (46490%num,(Fuint 1,[::ready]));(46488%num,(Fuint 1,[::false]))].
Lemma certificate a b c d e f r iv ready:
 T.check_typed_value_target 51293%num(Fuint 2)[::false;false](F.run_value_flow(front a b c d e f r iv ready)D.nodes)=true.
Proof. destruct a,b,c,d,e,f,r,iv,ready;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp F.run_value_flow T.check_typed_value_target.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem control_fields a b c d e f r iv ready:
 F.frontier_facts(V.view_types view)(A.lane_store view)(front a b c d e f r iv ready) ->
 TE.vtyp 51293%num(V.view_types view)=Fuint 2 /\Store.acc 51293%num(A.lane_store view)=[::false;false].
Proof. move=>Front. exact(T.checked_typed_value_target_sound _ _ _ _ _ choices phase[::] _ _ Front(D.equations view)(certificate a b c d e f r iv ready)). Qed.
Lemma connected_value position sink source width:
 List.In(position,(sink,source))DUTIBFControlFields.DUTIBFControlFields.connections ->
 TE.vtyp sink(V.view_types view)=Fuint width ->
 Store.acc sink(A.lane_store view)=C.fit(Fuint width)(Store.acc source(A.lane_store view)).
Proof.
 move=>Member Typ.
 have Pending:=DUTIBFControlFields.DUTIBFControlFields.connection_pending position sink source Member.
 have[word[Eval Sink]]:=V.view_connections view sink(@Eref VarOrder.T source)Pending.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(@Eref VarOrder.T source)choices phase[::] _ _ _ (erefl true))in Eval.
 have Equal:=Some_inj Eval. by rewrite Sink -Equal P.value_ref Typ.
Qed.
Theorem actual_odd_control:
 Store.acc 51294%num(A.lane_store view)=[::false;false] ->
 lsb(Store.acc 51406%num(A.lane_store view))=true ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 Store.acc 51293%num(A.lane_store view)=[::false;false].
Proof.
 move=>State Odd Flush.
 have[OT[ow[OV OS]]]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(75,115)51406%num _ (erefl _)(erefl true).
 have OW:size(Store.acc 51406%num(A.lane_store view))= 3.
 { by rewrite OS -OT(B.field_type view 51406%num(Fuint 3)ltac:(cbn[B.fields List.In];tauto))P.fit_uint_low size_low. }
 have[RT[rw[RV RS]]]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,7)51324%num _ (erefl _)(erefl true).
 have RW:size(Store.acc 51324%num(A.lane_store view))= 1.
 { by rewrite RS -RT(B.field_type view 51324%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto))P.fit_uint_low size_low. }
 have Branch:=connected_value 15631 46500%num 46499%num 4 ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)(B.field_type view 46500%num(Fuint 4)ltac:(cbn[B.fields List.In];tauto)).
 have Input:=connected_value 15596 46570%num 46569%num 1 ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)(B.field_type view 46570%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto)).
 have Ready:=connected_value 15636 46490%num 46489%num 1 ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)(DUTIBFControlFields.DUTIBFControlFields.field_type view 46490%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
 have BW:size(Store.acc 46500%num(A.lane_store view))= 4 by rewrite Branch P.fit_uint_low size_low.
 have IW:size(Store.acc 46570%num(A.lane_store view))= 1 by rewrite Input P.fit_uint_low size_low.
 have QW:size(Store.acc 46490%num(A.lane_store view))= 1 by rewrite Ready P.fit_uint_low size_low.
 have[a[b Offset]]:=I.shape_odd_three _ OW Odd.
 have[c[d[e[f Br]]]]:=I.shape_four _ BW.
 have[r RVC]:=I.shape_one _ RW.
 have[iv IV]:=I.shape_one _ IW.
 have[ready QR]:=I.shape_one _ QW.
 have Output:=connected_value 9979 46226%num 51301%num 1 ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)(DUTIBFControlFields.DUTIBFControlFields.field_type view 46226%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
 rewrite(I.actual_idle_odd_no_valid view State Odd Flush)in Output.
 have Front:F.frontier_facts(V.view_types view)(A.lane_store view)(front a b c d e f r iv ready).
 { unfold front. repeat constructor.
   - exact(B.field_type view 51294%num(Fuint 2)ltac:(cbn[B.fields List.In];tauto)).
   - exact State.
   - exact(B.field_type view 51406%num(Fuint 3)ltac:(cbn[B.fields List.In];tauto)).
   - exact Offset.
   - exact(B.field_type view 51324%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto)).
   - exact RVC.
   - exact(B.field_type view 46500%num(Fuint 4)ltac:(cbn[B.fields List.In];tauto)).
   - exact Br.
   - exact(B.field_type view 46570%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto)).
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
 Store.acc 51293%num(A.lane_store view)=[::false;false] ->
 Store.acc 51294%num(C.next_registers(V.view_state view))=[::false;false].
Proof.
 move=>Control.
 have ControlType:=IBFRedirectStateCancellation.IBFRedirectStateCancellation.control_type view 51293%num ltac:(cbn[IBFRedirectStateCancellation.IBFRedirectStateCancellation.targets List.In];tauto).
 have[word[Value Next]]:=A.lane_driver_value view 51294%num 2 46572%num SB.state_decl_prefix SB.state_decl_suffix SB.state_drive_prefix SB.state_drive_suffix SB.state_driver_body SB.state_decl_split SB.state_drive_split SB.state_reg_member SB.state_decl_before SB.state_decl_after SB.state_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value SB.state_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51294%num)(A.lane_store view)(V.view_types view)(erefl true))in Value.
 unfold SB.state_driver_body in Value. rewrite P.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ControlType !P.value_ref P.value_literal Control in Value.
 change(Some(if ~~is_zero(Store.acc 46571%num(A.lane_store view))then [::false;false] else [::false;false])=Some word)in Value.
 rewrite if_same in Value. inversion Value;subst word. exact Next.
Qed.
Theorem actual_odd_next_idle:
 Store.acc 51294%num(A.lane_store view)=[::false;false] ->
 lsb(Store.acc 51406%num(A.lane_store view))=true ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 Store.acc 51294%num(C.next_registers(V.view_state view))=[::false;false].
Proof. move=>State Odd Flush. exact(next_idle_from_control(actual_odd_control State Odd Flush)). Qed.
End Actual.
Theorem actual_two_view_recovery choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 Store.acc 51294%num(A.lane_store before)=[::false;false] ->
 lsb(Store.acc 51406%num(A.lane_store before))=true ->
 Store.acc 46488%num(A.lane_store before)=[::false] ->
 Store.acc 51294%num(A.lane_store after)=[::false;false] /\
 (Store.acc 46488%num(A.lane_store after)=[::false] ->
   lsb(Store.acc 51406%num(A.lane_store after))=false \/
   Store.acc 51301%num(A.lane_store after)=[::false]).
Proof.
 move=>State Odd Flush.
 have Next:=actual_odd_next_idle before State Odd Flush.
 have Carry:=A.lane_current_carry after 51294%num 2 46572%num SB.state_decl_prefix SB.state_decl_suffix(V.view_state before)(V.view_root before)SB.state_decl_split SB.state_decl_after DUTIBFStateInitialization.DUTIBFStateInitialization.pending_frame.
 have Idle:Store.acc 51294%num(A.lane_store after)=[::false;false] by rewrite Carry Next.
 split;first exact Idle.
 move=>AfterFlush. case Parity:(lsb(Store.acc 51406%num(A.lane_store after))).
 - right. exact(I.actual_idle_odd_no_valid after Idle Parity AfterFlush).
 - left. reflexivity.
Qed.
Print Assumptions actual_odd_next_idle.
End IBFIdleOddStateStep.
