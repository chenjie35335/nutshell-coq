From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ActualFlatEdgeView ActualRegisterLane DUTLSUCompletionRoute DUTLSUCompletionRouteBindings DUTLSUReverseCompletionSelectBindings EffectiveWriteIntent ParameterizedRFTransitionCone.
Module DUTLSUReverseCompletionSelect.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module B:=DUTLSUCompletionRouteBindings.DUTLSUCompletionRouteBindings.
Module S:=DUTLSUReverseCompletionSelectBindings.DUTLSUReverseCompletionSelectBindings.
Local Opaque NutCoreModel.lo_module_0_stmts C.pending C.type_env C.reg_ids.
Theorem selected_lsu_complete {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc 7967%num (A.lane_store view)=from_nat 3 1 ->
 is_zero (Store.acc 8256%num (A.lane_store view))=false ->
 Store.acc 41741%num (A.lane_store view)=[::true].
Proof.
 move=> FU Consume.
 have WidthType:TE.vtyp 41741%num (V.view_types view)=Fuint 1.
 { apply B.wire_type. cbn [B.wires List.In]; tauto. }
 have Alias:=A.lane_reference_connection view 41741%num 44983%num 1
   ltac:(apply S.pending;unfold S.statements;left;reflexivity) WidthType.
 have Width : size (Store.acc 41741%num (A.lane_store view)) = 1.
 { by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have [bit Encoded]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width.
 destruct bit; first exact Encoded.
 have Disabled:=DUTLSUCompletionRoute.DUTLSUCompletionRoute.lsu_incomplete_disables_consume view FU Encoded.
 rewrite Disabled in Consume. discriminate Consume.
Qed.
Corollary selected_lsu_active {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc 7967%num (A.lane_store view)=from_nat 3 1 ->
 is_zero (Store.acc 8256%num (A.lane_store view))=false ->
 is_zero (Store.acc 41741%num (A.lane_store view))=false.
Proof. move=> FU Consume. by rewrite (selected_lsu_complete view FU Consume). Qed.
Print Assumptions selected_lsu_complete.
End DUTLSUReverseCompletionSelect.
