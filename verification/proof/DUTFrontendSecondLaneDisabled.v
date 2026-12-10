From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTFrontendSecondLaneDisabledBindings ActualRegisterLane.
Module DUTFrontendSecondLaneDisabled.
Ltac member := apply DUTFrontendSecondLaneDisabledBindings.DUTFrontendSecondLaneDisabledBindings.member_pending;
 cbn [DUTFrontendSecondLaneDisabledBindings.DUTFrontendSecondLaneDisabledBindings.statements List.In];tauto.
Ltac wire_type := apply DUTFrontendSecondLaneDisabledBindings.DUTFrontendSecondLaneDisabledBindings.wire_type;
 cbn [DUTFrontendSecondLaneDisabledBindings.DUTFrontendSecondLaneDisabledBindings.wires List.In];tauto.
Theorem actual_output_valid_false {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (2221%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 have SourceType:TE.vtyp (48346%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by wire_type.
 have [word [Value Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (48346%num)
 (@Econst VarOrder.T(Fuint 1)[::false]) ltac:(member).
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (@Econst VarOrder.T(Fuint 1)[::false]) choices phase [::]
 (LoFormalExpr.LoFormalExpr.ConnectionBody (48346%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 change (Some [::false]=Some word) in Value.
 have Equal:=Some_inj Value. rewrite -Equal SourceType in Sink.
 have First:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (48449%num) (48346%num) 1 ltac:(member) ltac:(wire_type).
 have Second:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46655%num) (48449%num) 1 ltac:(member) ltac:(wire_type).
 have Third:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (2221%num) (46655%num) 1 ltac:(member) ltac:(wire_type).
 rewrite Third Second First Sink. reflexivity.
Qed.
Theorem actual_output_valid_zero {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (2221%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof. rewrite (actual_output_valid_false view). reflexivity. Qed.
Print Assumptions actual_output_valid_false.
Print Assumptions actual_output_valid_zero.
End DUTFrontendSecondLaneDisabled.
