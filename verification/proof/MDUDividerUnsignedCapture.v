From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTDivideUnsignedInputs MDUDividerSkipInitialization MDUDividerZeroSign UIntForwardingFacts.
Module MDUDividerUnsignedCapture.








Definition nodes:=MDUDividerZeroSign.MDUDividerZeroSign.nodes.
Definition frontier zero:seq(VarOrder.T*(fgtyp*bits)):=[::(44879%num,(Fuint 1,[::false]));(44878%num,(Fuint 1,[::false]));(44552%num,(Fuint 1,[::zero]))].
Lemma certificate zero:ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 44875%num(Fuint 1)[::false](ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier zero)nodes)=true.
Proof. destruct zero;vm_compute;reflexivity. Qed.
Ltac member:=cbn[MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma masked_sign sink bit port:
 List.In(@Snode VarOrder.T bit(@Eprim_unop VarOrder.T(Uextr 63 63)(@Eref VarOrder.T port)))MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements ->
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T bit)(@Eref VarOrder.T 44386%num)))MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements ->
 Store.acc 44386%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 TE.vtyp sink(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Extract And Signed.
 have[BitType _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(MDUDividerCaptureFields.MDUDividerCaptureFields.equation view _ _ Extract)Logic.eq_refl.
 change(TE.vtyp bit(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in BitType.
 have SignType:=MDUDividerCaptureFields.MDUDividerCaptureFields.field_type view 44386%num(Fuint 1)ltac:(cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto).
 have[Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(MDUDividerCaptureFields.MDUDividerCaptureFields.equation view _ _ And)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Typ,Value.
 rewrite BitType SignType in Typ,Value. rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Signed in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value.
 change(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc bit(ActualRegisterLane.ActualRegisterLane.lane_store view))[::false]))in Value.
 rewrite UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB in Value.
 change(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::head false(Store.acc bit(ActualRegisterLane.ActualRegisterLane.lane_store view))&&false])in Value.
 rewrite andbF in Value. exact(conj Typ Value).
Qed.
Theorem unsigned_signs:
 Store.acc 44386%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 44879%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 44878%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 44875%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Signed.
 have[AT AV]:=masked_sign 44879%num 44885%num 44390%num ltac:(member)ltac:(member)Signed.
 have[BT BV]:=masked_sign 44878%num 44882%num 44388%num ltac:(member)ltac:(member)Signed.
 have[DT _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.MDUDividerCaptureFields.equation view 44552%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 44388%num)(@Econst VarOrder.T(Fuint 64)(zeros 64)))ltac:(member))Logic.eq_refl.
 have DV:=MDUDividerSkipInitialization.MDUDividerSkipInitialization.divisor_zero_bit view.
 have Frontiers:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier(Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)==zeros 64)).
 { constructor;first exact(conj AT AV). constructor;first exact(conj BT BV). constructor;first exact(conj DT DV). constructor. }
 have Equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
 { apply List.Forall_forall. move=>st Member.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ MDUDividerZeroSign.MDUDividerZeroSign.tags Member.
   have InB:=(proj1(List.Forall_forall _ _)MDUDividerZeroSign.MDUDividerZeroSign.included)st Member.
   destruct st;try discriminate Tag. exact(MDUDividerCaptureFields.MDUDividerCaptureFields.equation view _ _ InB). }
 split;first exact AV. split;first exact BV.
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)Frontiers Equations(certificate _))).
Qed.
End Actual.
Theorem same_receipt_unsigned choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req tag:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 List.In tag[::5;7] ->Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 Store.acc 44505%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 44503%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend req=to_Zpos(Store.acc 44390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req=to_Zpos(Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Ghost Current Member Function.
 have[_[_ Signed]]:=DUTDivideUnsignedInputs.DUTDivideUnsignedInputs.full_unsigned view tag Member Function.
 have[PortA[PortB PortSign]]:=MDUDividerPortTransport.MDUDividerPortTransport.same_receipt_ports choices k states tokens stores current previous inputs view req Ghost Current.
 have[SavedA[SavedQ Rest]]:=MDUDividerRequestData.MDUDividerRequestData.history_data choices k states tokens stores current Ghost previous inputs view req Current.
 have[Born At]:=MDUDividerRequestGhost.MDUDividerRequestGhost.history_sources choices k states tokens stores current Ghost req Current.
 destruct Born as[birth[ss[ts[ms[pp[ii[launch_view[History Facts]]]]]]]].
 have Launch:=proj1(proj2 Facts).
 rewrite Launch in PortA,PortB,PortSign,SavedA,SavedQ.
 have LaunchSigned:Store.acc 44386%num(ActualRegisterLane.ActualRegisterLane.lane_store launch_view)=[::false]by rewrite PortSign Signed.
 have[ASign[BSign QSign]]:=unsigned_signs launch_view LaunchSigned.
 rewrite ASign in SavedA. rewrite QSign in SavedQ.
 split;first exact SavedA. split;first exact SavedQ.
 unfold MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend,MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor. rewrite Launch.
 rewrite(MDUDividerDividendAbsoluteValue.MDUDividerDividendAbsoluteValue.absolute_value launch_view)ASign.
 rewrite(MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.absolute_value launch_view)BSign.
 by rewrite PortA PortB.
Qed.
Print Assumptions unsigned_signs.
Print Assumptions same_receipt_unsigned.
End MDUDividerUnsignedCapture.
