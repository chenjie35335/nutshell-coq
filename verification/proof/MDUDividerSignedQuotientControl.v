From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require MDUDividerSignedCapture MDUDividerUnsignedCapture MDUDividerZeroSign MDUDividerSkipInitialization ValueFlowTypedTargets.
Module MDUDividerSignedQuotientControl.
Module C:=MDUDividerCaptureFields.MDUDividerCaptureFields.
Module B:=MDUDividerCaptureBindings.MDUDividerCaptureBindings.
Module S:=MDUDividerSignedCapture.MDUDividerSignedCapture.
Module F:=ValueFlowCertificates.ValueFlowCertificates.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Definition nodes:=MDUDividerZeroSign.MDUDividerZeroSign.nodes.
Definition frontier a b zero:seq(VarOrder.T*(fgtyp*bits)):=[::(44879%num,(Fuint 1,[::a]));(44878%num,(Fuint 1,[::b]));(44552%num,(Fuint 1,[::zero]))].
Lemma certificate a b zero:ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 44875%num(Fuint 1)[::xorb a b && ~~zero](F.run_value_flow(frontier a b zero)nodes)=true.
Proof. destruct a,b,zero;vm_compute;reflexivity. Qed.
Ltac member:=cbn[B.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma sign_node_type port bitid signid:
 List.In(@Snode VarOrder.T bitid(@Eprim_unop VarOrder.T(Uextr 63 63)(@Eref VarOrder.T port)))B.statements ->
 List.In(@Snode VarOrder.T signid(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T bitid)(@Eref VarOrder.T 44386%num)))B.statements ->
 TE.vtyp signid(V.view_types view)=Fuint 1.
Proof.
 move=>Extract Member.
 have ST:=C.field_type view 44386%num(Fuint 1)ltac:(cbn[C.fields List.In];tauto).
 have[BT _]:=P.node_legacy choices phase[::]_ _ _ _(C.equation view bitid _ Extract)Logic.eq_refl.
 change(TE.vtyp bitid(V.view_types view)=Fuint 1)in BT.
 have[Typ _]:=P.node_legacy choices phase[::]_ _ _ _(C.equation view signid _ Member)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Typ. rewrite BT ST in Typ. exact Typ.
Qed.
Theorem signed_quotient_sign:
 Store.acc 44386%num(L.lane_store view)=[::true] ->
 Store.acc 44875%num(L.lane_store view)=
 [::xorb(msb(Store.acc 44390%num(L.lane_store view)))(msb(Store.acc 44388%num(L.lane_store view))) && ~~(Store.acc 44388%num(L.lane_store view)==zeros 64)].
Proof.
 move=>Signed.
 have AT:=sign_node_type 44390%num 44885%num 44879%num ltac:(member)ltac:(member).
 have BT:=sign_node_type 44388%num 44882%num 44878%num ltac:(member)ltac:(member).
 have AV:=S.source_sign view 44390%num 44885%num 44879%num ltac:(cbn[C.fields List.In];tauto)
 (MDUDividerDividendAbsoluteValue.MDUDividerDividendAbsoluteValue.dividend_port_width view)ltac:(member)ltac:(member)Signed.
 have BV:=S.source_sign view 44388%num 44882%num 44878%num ltac:(cbn[C.fields List.In];tauto)
 (MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.divisor_port_width view)ltac:(member)ltac:(member)Signed.
 have[DT _]:=P.node_legacy choices phase[::]_ _ _ _
 (C.equation view 44552%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 44388%num)(@Econst VarOrder.T(Fuint 64)(zeros 64)))ltac:(member))Logic.eq_refl.
 have DV:=MDUDividerSkipInitialization.MDUDividerSkipInitialization.divisor_zero_bit view.
 have Frontiers:F.frontier_facts(V.view_types view)(L.lane_store view)
 (frontier(msb(Store.acc 44390%num(L.lane_store view)))(msb(Store.acc 44388%num(L.lane_store view)))(Store.acc 44388%num(L.lane_store view)==zeros 64)).
 { constructor;first exact(conj AT AV). constructor;first exact(conj BT BV). constructor;first exact(conj DT DV). constructor. }
 have Equations:List.Forall(F.actual_node_equation choices phase[::](V.view_types view)(L.lane_store view))nodes.
 { apply List.Forall_forall. move=>st Member.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ MDUDividerZeroSign.MDUDividerZeroSign.tags Member.
   have InB:=(proj1(List.Forall_forall _ _)MDUDividerZeroSign.MDUDividerZeroSign.included)st Member.
   destruct st;try discriminate Tag. exact(C.equation view _ _ InB). }
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::](V.view_types view)(L.lane_store view)Frontiers Equations(certificate _ _ _))).
Qed.
End Actual.
Print Assumptions signed_quotient_sign.
End MDUDividerSignedQuotientControl.
