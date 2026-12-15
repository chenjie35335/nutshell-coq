From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTREMSelectedResult MDUDividerSignedReceipt SignedRemainderMagnitudeAgreement ReferenceREMCoreArithmetic MDUDividerAllOutputMagnitudes.
Module DUTREMActualValue.






Theorem actual_value choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 6 ->
 is_zero(Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=ReferenceREMCoreArithmetic.ReferenceREMCoreArithmetic.calculate(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Ghost Current Function Output.
 have[Sign[AbsA AbsB]]:=MDUDividerSignedReceipt.MDUDividerSignedReceipt.same_receipt_signed choices k states tokens stores current previous inputs view req 6 Ghost Current ltac:(cbn[List.In];tauto)Function.
 have[Left[Right SignedPort]]:=DUTDivideSignedInputs.DUTDivideSignedInputs.full_signed view 6 ltac:(cbn[List.In];tauto)Function.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Left.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Right.
 have[_ Value]:=MDUDividerAllOutputMagnitudes.MDUDividerAllOutputMagnitudes.actual_value choices k states tokens stores current previous inputs view req Ghost Current Output.
 unfold MDUDividerAllOutputMagnitudes.MDUDividerAllOutputMagnitudes.remainder in Value. rewrite AbsA AbsB Left Right in Value.
 have Width:size(Store.acc 44515%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite(MDUDividerDatapathActual.MDUDividerDatapathActual.remainder_slice view)size_extract.
 have Agreement:=SignedRemainderMagnitudeAgreement.SignedRemainderMagnitudeAgreement.signed_remainder(Store.acc 44515%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view))Width Value.
 rewrite(DUTREMSelectedResult.DUTREMSelectedResult.raw_result view Function)
 (DUTDividerRemainderSignRestoration.DUTDividerRemainderSignRestoration.raw_remainder view)Sign Left.
 unfold ReferenceREMCoreArithmetic.ReferenceREMCoreArithmetic.calculate.
 have RW:size(sremB(low 64(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 64(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))=64 by rewrite size_sremB size_low.
 have Keep:low 64(sremB(low 64(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 64(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))=sremB(low 64(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 64(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite -{1}RW low_size.
 rewrite Keep.
 case E:(msb(low 64(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Agreement |- *;exact Agreement.
Qed.
Print Assumptions actual_value.
End DUTREMActualValue.
