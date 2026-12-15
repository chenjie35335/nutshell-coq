From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalExpr.
From NutProof Require DUTDividerRemainderSignRestoration MDUDividerRequestData DUTDivideControl DUTMULResult.
Module DUTREMSelectedResult.









Ltac member:=cbn[DUTMULResultBindings.DUTMULResultBindings.statements List.In];tauto.
Ltac wide:=apply DUTMULResultFacts.DUTMULResultFacts.type64;cbn[DUTMULResultBindings.DUTMULResultBindings.targets64 List.In];tauto.
Local Opaque TE.vtyp.
Theorem raw_result {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 6 ->
 Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 127 64(Store.acc 44437%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have Div:=DUTDivideControl.DUTDivideControl.control_value view 6 44382%num true ltac:(cbn[DUTDivideControl.DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.DUTDivideControl.fields List.In];tauto).
 have Rem:=DUTDivideControl.DUTDivideControl.control_value view 6 44436%num true ltac:(cbn[DUTDivideControl.DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.DUTDivideControl.fields DUTDivideControl.DUTDivideControl.remainder List.In];tauto).
 have Word:=DUTDivideControl.DUTDivideControl.control_value view 6 44427%num false ltac:(cbn[DUTDivideControl.DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.DUTDivideControl.fields DUTDivideControl.DUTDivideControl.word List.In];tauto).
 have EW:=DUTMULResult.DUTMULResult.mux64 view 44406%num 44427%num 44426%num 44425%num false ltac:(member)ltac:(wide)ltac:(wide)Word.
 have ED:=DUTMULResult.DUTMULResult.mux64 view 44425%num 44382%num 44433%num 44432%num true ltac:(member)ltac:(wide)ltac:(wide)Div.
 have ER:=DUTMULResult.DUTMULResult.mux64 view 44433%num 44436%num 44435%num 44434%num true ltac:(member)ltac:(wide)ltac:(wide)Rem.
 have[_ High]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44435%num(@Eprim_unop VarOrder.T(Uextr 127 64)(@Eref VarOrder.T 44437%num))ltac:(apply DUTMULResultBindings.DUTMULResultBindings.pending;member))Logic.eq_refl.
 change(Store.acc 44435%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 127 64(Store.acc 44437%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in High.
 have Typ:=DUTMULResultTypes.DUTMULResultTypes.field_type view 41693%num(Fuint 64)ltac:(cbn[DUTMULResultTypes.DUTMULResultTypes.typed_fields List.In];tauto).
 have Out:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41693%num 44406%num 64 ltac:(apply DUTMULResultBindings.DUTMULResultBindings.pending;member)Typ.
 rewrite Out EW ED ER High !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ (size_extract 127 64 _)).
Qed.
Theorem actual_remainder choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 6 ->
 Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 if is_zero(LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44879%num(MDUDividerRequestGhost.MDUDividerRequestGhost.launch req)))
 then Store.acc 44515%num(ActualRegisterLane.ActualRegisterLane.lane_store view)
 else negB(Store.acc 44515%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Ghost Current Function.
 have[Sign Rest]:=MDUDividerRequestData.MDUDividerRequestData.history_data choices k states tokens stores current Ghost previous inputs view req Current.
 rewrite(raw_result view Function)(DUTDividerRemainderSignRestoration.DUTDividerRemainderSignRestoration.raw_remainder view)Sign.
 reflexivity.
Qed.
Print Assumptions raw_result.
Print Assumptions actual_remainder.
End DUTREMSelectedResult.
