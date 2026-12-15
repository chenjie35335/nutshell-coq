From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalExpr.
From NutProof Require DUTDivideZeroResult DUTDividerQuotientSignRestoration MDUDividerRequestData.
Module DUTDIVSelectedResult.








Ltac member:=cbn[DUTMULResultBindings.DUTMULResultBindings.statements List.In];tauto.
Ltac wide:=apply DUTMULResultFacts.DUTMULResultFacts.type64;cbn[DUTMULResultBindings.DUTMULResultBindings.targets64 List.In];tauto.
Local Opaque TE.vtyp.
Theorem raw_result {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 4 ->
 Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=low 64(Store.acc 44437%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have Base:=DUTDivideZeroResult.DUTDivideZeroResult.unword_quotient view 4 ltac:(cbn[DUTDivideControl.DUTDivideControl.quotient_tags List.In];tauto)Function.
 have Word:=DUTDivideControl.DUTDivideControl.control_value view 4 44427%num false ltac:(cbn[DUTDivideControl.DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.DUTDivideControl.fields DUTDivideControl.DUTDivideControl.word List.In];tauto).
 have Mux:=DUTMULResult.DUTMULResult.mux64 view 44406%num 44427%num 44426%num 44425%num false ltac:(member)ltac:(wide)ltac:(wide)Word.
 have Typ:=DUTMULResultTypes.DUTMULResultTypes.field_type view 41693%num(Fuint 64)ltac:(cbn[DUTMULResultTypes.DUTMULResultTypes.typed_fields List.In];tauto).
 have Out:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41693%num 44406%num 64 ltac:(apply DUTMULResultBindings.DUTMULResultBindings.pending;member)Typ.
 rewrite Out Mux Base !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 by rewrite !(low_low _ (leqnn 64)).
Qed.
Theorem actual_quotient choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 4 ->
 Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 if is_zero(LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44875%num(MDUDividerRequestGhost.MDUDividerRequestGhost.launch req)))
 then Store.acc 44518%num(ActualRegisterLane.ActualRegisterLane.lane_store view)
 else negB(Store.acc 44518%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Ghost Current Function.
 have[_[Sign Rest]]:=MDUDividerRequestData.MDUDividerRequestData.history_data choices k states tokens stores current Ghost previous inputs view req Current.
 rewrite(raw_result view Function)(DUTDividerQuotientSignRestoration.DUTDividerQuotientSignRestoration.raw_quotient view)Sign.
 reflexivity.
Qed.
Print Assumptions raw_result.
Print Assumptions actual_quotient.
End DUTDIVSelectedResult.
