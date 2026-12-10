From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalExpr.
From NutProof Require DUTDIVUSelectedResult DUTDividerRemainderSignRestoration MDUDividerAllOutputMagnitudes MDUDividerRequestData.
Module DUTREMSelectedResult.
Module B:=DUTMULResultBindings.DUTMULResultBindings.
Module F:=DUTMULResultFacts.DUTMULResultFacts.
Module C:=DUTDivideControl.DUTDivideControl.
Module G:=MDUDividerRequestGhost.MDUDividerRequestGhost.
Module A:=MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.
Module M:=MDUDividerAllOutputMagnitudes.MDUDividerAllOutputMagnitudes.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Ltac member:=cbn[B.statements List.In];tauto.
Ltac wide:=apply F.type64;cbn[B.targets64 List.In];tauto.
Local Opaque TE.vtyp.
Theorem raw_result {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 41547%num(L.lane_store view)=from_nat 7 6 ->
 Store.acc 41693%num(L.lane_store view)=extract 127 64(Store.acc 44437%num(L.lane_store view)).
Proof.
 move=>Function.
 have Div:=C.control_value view 6 44382%num true ltac:(cbn[C.tags List.In];tauto)Function ltac:(cbn[C.fields List.In];tauto).
 have Rem:=C.control_value view 6 44436%num true ltac:(cbn[C.tags List.In];tauto)Function ltac:(cbn[C.fields C.remainder List.In];tauto).
 have Word:=C.control_value view 6 44427%num false ltac:(cbn[C.tags List.In];tauto)Function ltac:(cbn[C.fields C.word List.In];tauto).
 have EW:=DUTMULResult.DUTMULResult.mux64 view 44406%num 44427%num 44426%num 44425%num false ltac:(member)ltac:(wide)ltac:(wide)Word.
 have ED:=DUTMULResult.DUTMULResult.mux64 view 44425%num 44382%num 44433%num 44432%num true ltac:(member)ltac:(wide)ltac:(wide)Div.
 have ER:=DUTMULResult.DUTMULResult.mux64 view 44433%num 44436%num 44435%num 44434%num true ltac:(member)ltac:(wide)ltac:(wide)Rem.
 have[_ High]:=P.node_legacy choices phase[::]_ _ _ _
 (V.view_nodes view 44435%num(@Eprim_unop VarOrder.T(Uextr 127 64)(@Eref VarOrder.T 44437%num))ltac:(apply B.pending;member))Logic.eq_refl.
 change(Store.acc 44435%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 127 64(Store.acc 44437%num(L.lane_store view))))in High.
 have Typ:=DUTMULResultTypes.DUTMULResultTypes.field_type view 41693%num(Fuint 64)ltac:(cbn[DUTMULResultTypes.DUTMULResultTypes.typed_fields List.In];tauto).
 have Out:=L.lane_reference_connection view 41693%num 44406%num 64 ltac:(apply B.pending;member)Typ.
 rewrite Out EW ED ER High !P.fit_idempotent.
 exact(P.fit_at_width 64 _ (size_extract 127 64 _)).
Qed.
Theorem actual_remainder choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41547%num(L.lane_store view)=from_nat 7 6 ->
 Store.acc 41693%num(L.lane_store view)=
 if is_zero(LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44879%num(G.launch req)))
 then Store.acc 44515%num(L.lane_store view)
 else negB(Store.acc 44515%num(L.lane_store view)).
Proof.
 move=>Ghost Current Function.
 have[Sign Rest]:=MDUDividerRequestData.MDUDividerRequestData.history_data choices k states tokens stores current Ghost previous inputs view req Current.
 rewrite(raw_result view Function)(DUTDividerRemainderSignRestoration.DUTDividerRemainderSignRestoration.raw_remainder view)Sign.
 reflexivity.
Qed.
Print Assumptions raw_result.
Print Assumptions actual_remainder.
End DUTREMSelectedResult.
