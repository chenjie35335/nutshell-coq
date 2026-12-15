From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ActualFlatEdgeView ActualRegisterLane DUTLSUCompletionRoute DUTLSUCompletionRouteBindings DUTLSUReverseCompletionSelectBindings EffectiveWriteIntent ParameterizedRFTransitionCone.
Module DUTLSUReverseCompletionSelect.





Local Opaque NutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env firrtl.LoCircuit.LoCircuit.reg_ids.
Theorem selected_lsu_complete {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 7967%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 is_zero (Store.acc 8256%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 41741%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> FU Consume.
 have WidthType:TE.vtyp 41741%num (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply NutProof.DUTLSUCompletionRouteBindings.DUTLSUCompletionRouteBindings.wire_type. cbn [NutProof.DUTLSUCompletionRouteBindings.DUTLSUCompletionRouteBindings.wires List.In]; tauto. }
 have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41741%num 44983%num 1
   ltac:(apply NutProof.DUTLSUReverseCompletionSelectBindings.DUTLSUReverseCompletionSelectBindings.pending;unfold NutProof.DUTLSUReverseCompletionSelectBindings.DUTLSUReverseCompletionSelectBindings.statements;left;reflexivity) WidthType.
 have Width : size (Store.acc 41741%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1.
 { by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have [bit Encoded]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width.
 destruct bit; first exact Encoded.
 have Disabled:=DUTLSUCompletionRoute.DUTLSUCompletionRoute.lsu_incomplete_disables_consume view FU Encoded.
 rewrite Disabled in Consume. discriminate Consume.
Qed.
Corollary selected_lsu_active {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 7967%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 is_zero (Store.acc 8256%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero (Store.acc 41741%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof. move=> FU Consume. by rewrite (selected_lsu_complete view FU Consume). Qed.
Print Assumptions selected_lsu_complete.
End DUTLSUReverseCompletionSelect.
