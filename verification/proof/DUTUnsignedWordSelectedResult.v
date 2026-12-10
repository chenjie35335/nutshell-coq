From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTDivideZeroResult DUTUnsignedWordControl MDUDividerUnsignedWordCapture DUTDividerUnsignedRemainder MDUDividerAllOutputMagnitudes.
Module DUTUnsignedWordSelectedResult.
Module B:=DUTMULResultBindings.DUTMULResultBindings.
Module F:=DUTMULResultFacts.DUTMULResultFacts.
Module C:=DUTDivideControl.DUTDivideControl.
Module G:=MDUDividerRequestGhost.MDUDividerRequestGhost.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module W:=Word32SignExtensionFacts.Word32SignExtensionFacts.
Ltac member:=cbn[B.statements List.In];tauto.
Ltac wide:=apply F.type64;cbn[B.targets64 List.In];tauto.
Local Opaque TE.vtyp.
Theorem quotient choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41547%num(L.lane_store view)=from_nat 7 13 ->
 Store.acc 41693%num(L.lane_store view)=W.calculate(Store.acc 44518%num(L.lane_store view)).
Proof.
 move=>Ghost Current Function.
 have Selected:=DUTUnsignedWordControl.DUTUnsignedWordControl.selected_word view 13 ltac:(cbn[List.In];tauto)Function.
 have Base:=DUTDivideZeroResult.DUTDivideZeroResult.unword_quotient view 13 ltac:(cbn[C.quotient_tags List.In];tauto)Function.
 have[_[QSign Rest]]:=MDUDividerUnsignedWordCapture.MDUDividerUnsignedWordCapture.same_receipt_unsigned_word choices k states tokens stores current previous inputs view req 13 Ghost Current ltac:(cbn[List.In];tauto)Function.
 have Raw:=DUTDividerOutputFacts.DUTDividerOutputFacts.raw_quotient view QSign.
 by rewrite Selected Base Raw.
Qed.
Theorem unword_remainder {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc 41547%num(L.lane_store view)=from_nat 7 15 ->
 Store.acc 44425%num(L.lane_store view)=extract 127 64(Store.acc 44437%num(L.lane_store view)).
Proof.
 move=>Function.
 have Div:=C.control_value view 15 44382%num true ltac:(cbn[C.tags List.In];tauto)Function ltac:(cbn[C.fields List.In];tauto).
 have Rem:=C.control_value view 15 44436%num true ltac:(cbn[C.tags List.In];tauto)Function ltac:(cbn[C.fields C.remainder List.In];tauto).
 have ED:=DUTMULResult.DUTMULResult.mux64 view 44425%num 44382%num 44433%num 44432%num true ltac:(member)ltac:(wide)ltac:(wide)Div.
 have ER:=DUTMULResult.DUTMULResult.mux64 view 44433%num 44436%num 44435%num 44434%num true ltac:(member)ltac:(wide)ltac:(wide)Rem.
 have[_ High]:=P.node_legacy choices phase[::]_ _ _ _
 (V.view_nodes view 44435%num(@Eprim_unop VarOrder.T(Uextr 127 64)(@Eref VarOrder.T 44437%num))ltac:(apply B.pending;member))Logic.eq_refl.
 change(Store.acc 44435%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 127 64(Store.acc 44437%num(L.lane_store view))))in High.
 rewrite ED ER High !P.fit_idempotent.
 exact(P.fit_at_width 64 _ (size_extract 127 64 _)).
Qed.
Theorem remainder choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41547%num(L.lane_store view)=from_nat 7 15 ->
 Store.acc 41693%num(L.lane_store view)=W.calculate(Store.acc 44515%num(L.lane_store view)).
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
