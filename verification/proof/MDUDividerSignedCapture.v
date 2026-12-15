From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require DUTDivideSignedInputs MDUDividerCaptureFields UIntForwardingFacts MDUDividerRequestData.
Module MDUDividerSignedCapture.






Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma source_sign port bitid signid:
 List.In(port,Fuint 64)NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.fields ->size(Store.acc port(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64 ->
 List.In(@Snode VarOrder.T bitid(@Eprim_unop VarOrder.T(Uextr 63 63)(@Eref VarOrder.T port)))NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements ->
 List.In(@Snode VarOrder.T signid(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T bitid)(@Eref VarOrder.T 44386%num)))NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements ->
 Store.acc 44386%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc signid(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::msb(Store.acc port(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 move=>Port Width Extract Member Signed.
 have PT:=NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.field_type view port(Fuint 64)Port.
 have ST:=NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.field_type view 44386%num(Fuint 1)ltac:(cbn[NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto).
 have[BT BV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.equation view _ _ Extract)Logic.eq_refl.
 change(TE.vtyp bitid(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in BT.
 change(Store.acc bitid(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 63 63(Store.acc port(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in BV.
 have ExtractMSB:=extract_msb(Store.acc port(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite Width in ExtractMSB.
 have Bit:Store.acc bitid(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::msb(Store.acc port(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))].
 { rewrite BV ExtractMSB. destruct(msb(Store.acc port(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity. }
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.equation view _ _ Member)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite BT ST !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Bit Signed in Value.
 destruct(msb(Store.acc port(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Value.
Qed.
Theorem signed_signs tag:
 List.In tag[::4;6] ->Store.acc 41547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 Store.acc 44879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::msb(Store.acc 44390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))] /\
 Store.acc 44878%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::msb(Store.acc 44388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 move=>Member Function.
 have[_[_ Signed]]:=DUTDivideSignedInputs.DUTDivideSignedInputs.full_signed view tag Member Function.
 split.
 - exact(source_sign 44390%num 44885%num 44879%num ltac:(cbn[NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto)
   (MDUDividerDividendAbsoluteValue.MDUDividerDividendAbsoluteValue.dividend_port_width view)
   ltac:(cbn[NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto)ltac:(cbn[NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto)Signed).
 - exact(source_sign 44388%num 44882%num 44878%num ltac:(cbn[NutProof.MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto)
   (MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.divisor_port_width view)
   ltac:(cbn[NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto)ltac:(cbn[NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto)Signed).
Qed.
End Actual.
Print Assumptions source_sign.
Print Assumptions signed_signs.
End MDUDividerSignedCapture.
