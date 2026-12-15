From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTSignedWordSelectedResult DUTSignedWordInputs MDUDividerSignedWordReceipt SignedRemainderMagnitudeAgreement SignedWordRemainderAgreement.
Module DUTREMWActualValue.







Theorem actual_value choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 14 ->
 is_zero(Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.calculate(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Ghost Current Function Output.
 have[Sign[AbsA AbsB]]:=MDUDividerSignedWordReceipt.MDUDividerSignedWordReceipt.same_receipt_signed choices k states tokens stores current previous inputs view req 14 Ghost Current ltac:(cbn[List.In];tauto)Function.
 have[Left Right]:=DUTSignedWordInputs.DUTSignedWordInputs.formatted_inputs view 14 ltac:(cbn[List.In];tauto)Function.
 have[_ Value]:=MDUDividerAllOutputMagnitudes.MDUDividerAllOutputMagnitudes.actual_value choices k states tokens stores current previous inputs view req Ghost Current Output.
 unfold MDUDividerAllOutputMagnitudes.MDUDividerAllOutputMagnitudes.remainder in Value. rewrite AbsA AbsB Left Right in Value.
 have Width:size(Store.acc 44515%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite(MDUDividerDatapathActual.MDUDividerDatapathActual.remainder_slice view)size_extract.
 have ValueLow:to_Zpos(Store.acc 44515%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=
 (if Z.eqb(to_Zpos(absB(low 64(Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))))0
 then to_Zpos(absB(low 64(Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))))
 else to_Zpos(absB(low 64(Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))))mod to_Zpos(absB(low 64(Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))))%Z.
 { rewrite !Word32SignExtensionFacts.Word32SignExtensionFacts.low64. exact Value. }
 have Agreement:=SignedRemainderMagnitudeAgreement.SignedRemainderMagnitudeAgreement.signed_remainder(Store.acc 44515%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))Width ValueLow.
 rewrite !Word32SignExtensionFacts.Word32SignExtensionFacts.low64 in Agreement.
 have Raw:(if is_zero(Store.acc 44505%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 44515%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else negB(Store.acc 44515%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=
 sremB(Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 { rewrite Sign Left. case:(msb(Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Agreement |- *;exact Agreement. }
 rewrite(DUTSignedWordSelectedResult.DUTSignedWordSelectedResult.remainder_actual view Function)Raw.
 exact(SignedWordRemainderAgreement.SignedWordRemainderAgreement.actual_word_remainder _ _).
Qed.
Print Assumptions actual_value.
End DUTREMWActualValue.
