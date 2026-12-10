From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerSignedCapture MDUDividerSignedReceipt MDUDividerZeroSign MDUDividerSkipInitialization ValueFlowTypedTargets.
Module MDUDividerSignedQuotientReceipt.
Module S:=MDUDividerSignedCapture.MDUDividerSignedCapture.
Module C:=MDUDividerCaptureFields.MDUDividerCaptureFields.
Module B:=MDUDividerCaptureBindings.MDUDividerCaptureBindings.
Module G:=MDUDividerRequestGhost.MDUDividerRequestGhost.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module F:=ValueFlowCertificates.ValueFlowCertificates.
Definition nodes:=MDUDividerZeroSign.MDUDividerZeroSign.nodes.
Definition frontier(a b zero:bool):seq(VarOrder.T*(fgtyp*bits)):=
 [::(44879%num,(Fuint 1,[::a]));(44878%num,(Fuint 1,[::b]));(44552%num,(Fuint 1,[::zero]))].
Lemma certificate a b zero:
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 44875%num(Fuint 1)[::(a!=b)&& ~~zero]
 (F.run_value_flow(frontier a b zero)nodes)=true.
Proof. destruct a,b,zero;vm_compute;reflexivity. Qed.
Theorem source_quotient_sign {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 44386%num(L.lane_store view)=[::true] ->
 Store.acc 44875%num(L.lane_store view)=
 [::(msb(Store.acc 44390%num(L.lane_store view))!=msb(Store.acc 44388%num(L.lane_store view)))&&
 ~~(Store.acc 44388%num(L.lane_store view)==zeros 64)].
Proof.
 move=>Signed.
 have AV:=S.source_sign view 44390%num 44885%num 44879%num ltac:(cbn[C.fields List.In];tauto)
 (MDUDividerDividendAbsoluteValue.MDUDividerDividendAbsoluteValue.dividend_port_width view)
 ltac:(cbn[B.statements List.In];tauto)ltac:(cbn[B.statements List.In];tauto)Signed.
 have BV:=S.source_sign view 44388%num 44882%num 44878%num ltac:(cbn[C.fields List.In];tauto)
 (MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.divisor_port_width view)
 ltac:(cbn[B.statements List.In];tauto)ltac:(cbn[B.statements List.In];tauto)Signed.
 have AT:=C.target_type view 44879%num(Fuint 1)ltac:(cbn[C.targets List.In];tauto).
 have[BitType _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (C.equation view 44882%num(@Eprim_unop VarOrder.T(Uextr 63 63)(@Eref VarOrder.T 44388%num))ltac:(cbn[B.statements List.In];tauto))Logic.eq_refl.
 change(TE.vtyp 44882%num(V.view_types view)=Fuint 1)in BitType.
 have ST:=C.field_type view 44386%num(Fuint 1)ltac:(cbn[C.fields List.In];tauto).
 have[BT _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (C.equation view 44878%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 44882%num)(@Eref VarOrder.T 44386%num))ltac:(cbn[B.statements List.In];tauto))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in BT. rewrite BitType ST in BT.
 have[DT _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (C.equation view 44552%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 44388%num)(@Econst VarOrder.T(Fuint 64)(zeros 64)))ltac:(cbn[B.statements List.In];tauto))Logic.eq_refl.
 have DV:=MDUDividerSkipInitialization.MDUDividerSkipInitialization.divisor_zero_bit view.
 have Front:F.frontier_facts(V.view_types view)(L.lane_store view)
 (frontier(msb(Store.acc 44390%num(L.lane_store view)))(msb(Store.acc 44388%num(L.lane_store view)))(Store.acc 44388%num(L.lane_store view)==zeros 64)).
 { constructor;first exact(conj AT AV). constructor;first exact(conj BT BV). constructor;first exact(conj DT DV). constructor. }
 have Equations:List.Forall(F.actual_node_equation choices phase[::](V.view_types view)(L.lane_store view))nodes.
 { apply List.Forall_forall. move=>st Member.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ MDUDividerZeroSign.MDUDividerZeroSign.tags Member.
   have Included:=(proj1(List.Forall_forall _ _)MDUDividerZeroSign.MDUDividerZeroSign.included)st Member.
   destruct st;try discriminate Tag. exact(C.equation view _ _ Included). }
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::](V.view_types view)(L.lane_store view)Front Equations(certificate _ _ _))).
Qed.
Theorem same_receipt_sign choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req tag:
 G.history choices k states tokens stores current ->current=Some req ->
 List.In tag[::4;6] ->Store.acc 41547%num(L.lane_store view)=from_nat 7 tag ->
 Store.acc 44503%num(L.lane_store view)=
 [::(msb(Store.acc 44390%num(L.lane_store view))!=msb(Store.acc 44388%num(L.lane_store view)))&&
 ~~(Store.acc 44388%num(L.lane_store view)==zeros 64)].
Proof.
 move=>Ghost Current Member Function.
 have[_[_ Signed]]:=DUTDivideSignedInputs.DUTDivideSignedInputs.full_signed view tag Member Function.
 have[PortA[PortB PortSign]]:=MDUDividerPortTransport.MDUDividerPortTransport.same_receipt_ports choices k states tokens stores current previous inputs view req Ghost Current.
 have[_[Saved Rest]]:=MDUDividerRequestData.MDUDividerRequestData.history_data choices k states tokens stores current Ghost previous inputs view req Current.
 have[Born At]:=G.history_sources choices k states tokens stores current Ghost req Current.
 destruct Born as[birth[ss[ts[ms[pp[ii[launch_view[History Facts]]]]]]]].
 have Launch:=proj1(proj2 Facts).
 rewrite Launch in PortA,PortB,PortSign,Saved.
 have LaunchSigned:Store.acc 44386%num(L.lane_store launch_view)=[::true]by rewrite PortSign Signed.
 have Sign:=source_quotient_sign launch_view LaunchSigned.
 rewrite PortA PortB in Sign. rewrite Saved Sign.
 destruct(msb(Store.acc 44390%num(L.lane_store view))),
 (msb(Store.acc 44388%num(L.lane_store view))),
 (Store.acc 44388%num(L.lane_store view)==zeros 64);reflexivity.
Qed.
Print Assumptions source_quotient_sign.
Print Assumptions same_receipt_sign.
End MDUDividerSignedQuotientReceipt.
