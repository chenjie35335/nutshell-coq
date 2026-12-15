From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTDIVSelectedResult MDUDividerSignedReceipt MDUDividerSignedQuotientReceipt SignedQuotientMagnitudeAgreement ReferenceDIVOverflowCompatibility.
From NutProof Require MDUDividerAllOutputMagnitudes.
Module DUTDIVActualValue.





Theorem actual_value choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 4 ->
 is_zero(Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.isa_calculate
 (Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Ghost Current Function Output.
 have[_[AbsA AbsB]]:=MDUDividerSignedReceipt.MDUDividerSignedReceipt.same_receipt_signed choices k states tokens stores current previous inputs view req 4 Ghost Current ltac:(cbn[List.In];tauto)Function.
 have Sign:=MDUDividerSignedQuotientReceipt.MDUDividerSignedQuotientReceipt.same_receipt_sign choices k states tokens stores current previous inputs view req 4 Ghost Current ltac:(cbn[List.In];tauto)Function.
 have[Left[Right SignedPort]]:=DUTDivideSignedInputs.DUTDivideSignedInputs.full_signed view 4 ltac:(cbn[List.In];tauto)Function.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Left. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Right.
 have[Value _]:=MDUDividerAllOutputMagnitudes.MDUDividerAllOutputMagnitudes.actual_value choices k states tokens stores current previous inputs view req Ghost Current Output.
 unfold MDUDividerAllOutputMagnitudes.MDUDividerAllOutputMagnitudes.quotient in Value. rewrite AbsA AbsB Left Right in Value.
 have Width:size(Store.acc 44518%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite(proj2(MDUDividerDatapathActual.MDUDividerDatapathActual.shift_parts view))size_extract.
 have Agreement:=SignedQuotientMagnitudeAgreement.SignedQuotientMagnitudeAgreement.signed_quotient
 (Store.acc 44518%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view))Width Value.
 rewrite(DUTDIVSelectedResult.DUTDIVSelectedResult.raw_result view Function)
 (DUTDividerQuotientSignRestoration.DUTDividerQuotientSignRestoration.raw_quotient view)Sign Left Right.
 case Zero:(low 64(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view))==zeros 64)in Agreement |- *;
 case AS:(msb(low 64(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Agreement |- *;
 case BS:(msb(low 64(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Agreement |- *;exact Agreement.
Qed.
Theorem actual_reference_compatible choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 4 ->
 is_zero(Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.exceptional_pair
 (Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.reference_calculate
 (Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Ghost Current Function Output Compatible.
 rewrite(actual_value choices k states tokens stores current previous inputs view req Ghost Current Function Output).
 symmetry. exact(ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.outside_exact_pair _ _ Compatible).
Qed.
Print Assumptions actual_value.
Print Assumptions actual_reference_compatible.
End DUTDIVActualValue.
