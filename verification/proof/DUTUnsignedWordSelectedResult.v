From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTDivideZeroResult DUTUnsignedWordControl MDUDividerUnsignedWordCapture DUTDividerUnsignedRemainder MDUDividerAllOutputMagnitudes.
Module DUTUnsignedWordSelectedResult.








Ltac member:=cbn[DUTMULResultBindings.DUTMULResultBindings.statements List.In];tauto.
Ltac wide:=apply DUTMULResultFacts.DUTMULResultFacts.type64;cbn[DUTMULResultBindings.DUTMULResultBindings.targets64 List.In];tauto.
Local Opaque TE.vtyp.
Theorem quotient choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 13 ->
 Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 44518%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Ghost Current Function.
 have Selected:=DUTUnsignedWordControl.DUTUnsignedWordControl.selected_word view 13 ltac:(cbn[List.In];tauto)Function.
 have Base:=DUTDivideZeroResult.DUTDivideZeroResult.unword_quotient view 13 ltac:(cbn[DUTDivideControl.DUTDivideControl.quotient_tags List.In];tauto)Function.
 have[_[QSign Rest]]:=MDUDividerUnsignedWordCapture.MDUDividerUnsignedWordCapture.same_receipt_unsigned_word choices k states tokens stores current previous inputs view req 13 Ghost Current ltac:(cbn[List.In];tauto)Function.
 have Raw:=DUTDividerOutputFacts.DUTDividerOutputFacts.raw_quotient view QSign.
 by rewrite Selected Base Raw.
Qed.
Theorem unword_remainder {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 15 ->
 Store.acc 44425%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 127 64(Store.acc 44437%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have Div:=DUTDivideControl.DUTDivideControl.control_value view 15 44382%num true ltac:(cbn[DUTDivideControl.DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.DUTDivideControl.fields List.In];tauto).
 have Rem:=DUTDivideControl.DUTDivideControl.control_value view 15 44436%num true ltac:(cbn[DUTDivideControl.DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.DUTDivideControl.fields DUTDivideControl.DUTDivideControl.remainder List.In];tauto).
 have ED:=DUTMULResult.DUTMULResult.mux64 view 44425%num 44382%num 44433%num 44432%num true ltac:(member)ltac:(wide)ltac:(wide)Div.
 have ER:=DUTMULResult.DUTMULResult.mux64 view 44433%num 44436%num 44435%num 44434%num true ltac:(member)ltac:(wide)ltac:(wide)Rem.
 have[_ High]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44435%num(@Eprim_unop VarOrder.T(Uextr 127 64)(@Eref VarOrder.T 44437%num))ltac:(apply DUTMULResultBindings.DUTMULResultBindings.pending;member))Logic.eq_refl.
 change(Store.acc 44435%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 127 64(Store.acc 44437%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in High.
 rewrite ED ER High !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ (size_extract 127 64 _)).
Qed.
Theorem remainder choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 15 ->
 Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 44515%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Ghost Current Function.
 have Selected:=DUTUnsignedWordControl.DUTUnsignedWordControl.selected_word view 15 ltac:(cbn[List.In];tauto)Function.
 have[ASign Rest]:=MDUDividerUnsignedWordCapture.MDUDividerUnsignedWordCapture.same_receipt_unsigned_word choices k states tokens stores current previous inputs view req 15 Ghost Current ltac:(cbn[List.In];tauto)Function.
 rewrite Selected(unword_remainder view Function).
 by rewrite(DUTDividerUnsignedRemainder.DUTDividerUnsignedRemainder.raw_remainder view ASign).
Qed.
Print Assumptions quotient.
Print Assumptions remainder.
End DUTUnsignedWordSelectedResult.
