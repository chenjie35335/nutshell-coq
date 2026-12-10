From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTSignedWordSelectedResult DUTSignedWordInputs MDUDividerSignedWordReceipt MDUDividerSignedWordQuotientReceipt DUTDividerQuotientSignRestoration SignedQuotientMagnitudeAgreement SignedWordQuotientAgreement.
From NutProof Require MDUDividerAllOutputMagnitudes.
Module DUTDIVWActualValue.
Module G:=MDUDividerRequestGhost.MDUDividerRequestGhost.
Module M:=MDUDividerAllOutputMagnitudes.MDUDividerAllOutputMagnitudes.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module W:=Word32SignExtensionFacts.Word32SignExtensionFacts.
Module I:=ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.
Theorem actual_value choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41547%num(L.lane_store view)=from_nat 7 12 ->
 is_zero(Store.acc 44420%num(L.lane_store view))=false ->
 Store.acc 41693%num(L.lane_store view)=SignedWordQuotientAgreement.SignedWordQuotientAgreement.calculate(Store.acc 41549%num(L.lane_store view))(Store.acc 41548%num(L.lane_store view)).
Proof.
 move=>Ghost Current Function Output.
 have[_[AbsA AbsB]]:=MDUDividerSignedWordReceipt.MDUDividerSignedWordReceipt.same_receipt_signed choices k states tokens stores current previous inputs view req 12 Ghost Current ltac:(cbn[List.In];tauto)Function.
 have Sign:=MDUDividerSignedWordQuotientReceipt.MDUDividerSignedWordQuotientReceipt.same_receipt_sign choices k states tokens stores current previous inputs view req Ghost Current Function.
 have[Left Right]:=DUTSignedWordInputs.DUTSignedWordInputs.formatted_inputs view 12 ltac:(cbn[List.In];tauto)Function.
 have[Value _]:=M.actual_value choices k states tokens stores current previous inputs view req Ghost Current Output.
 unfold M.quotient in Value. rewrite AbsA AbsB Left Right in Value.
 have Width:size(Store.acc 44518%num(L.lane_store view))=64 by rewrite(proj2(MDUDividerDatapathActual.MDUDividerDatapathActual.shift_parts view))size_extract.
 have ValueLow:to_Zpos(Store.acc 44518%num(L.lane_store view))=
 (if Z.eqb(to_Zpos(absB(low 64(W.calculate(Store.acc 41548%num(L.lane_store view))))))0 then (2^64-1)%Z
 else to_Zpos(absB(low 64(W.calculate(Store.acc 41549%num(L.lane_store view)))))/to_Zpos(absB(low 64(W.calculate(Store.acc 41548%num(L.lane_store view))))))%Z.
 { rewrite !W.low64. exact Value. }
 have Agreement:=SignedQuotientMagnitudeAgreement.SignedQuotientMagnitudeAgreement.signed_quotient
 (Store.acc 44518%num(L.lane_store view))(W.calculate(Store.acc 41549%num(L.lane_store view)))(W.calculate(Store.acc 41548%num(L.lane_store view)))Width ValueLow.
 rewrite !W.low64 in Agreement.
 have Raw:(if is_zero(Store.acc 44503%num(L.lane_store view))then Store.acc 44518%num(L.lane_store view)else negB(Store.acc 44518%num(L.lane_store view)))=
 I.isa_calculate(W.calculate(Store.acc 41549%num(L.lane_store view)))(W.calculate(Store.acc 41548%num(L.lane_store view))).
 { rewrite Sign Left Right.
   case Zero:(W.calculate(Store.acc 41548%num(L.lane_store view))==zeros 64)in Agreement |- *;
   case AS:(msb(W.calculate(Store.acc 41549%num(L.lane_store view))))in Agreement |- *;
   case BS:(msb(W.calculate(Store.acc 41548%num(L.lane_store view))))in Agreement |- *;exact Agreement. }
 rewrite(DUTSignedWordSelectedResult.DUTSignedWordSelectedResult.quotient_raw view Function)
 (DUTDividerQuotientSignRestoration.DUTDividerQuotientSignRestoration.raw_quotient view)Raw.
 exact(SignedWordQuotientAgreement.SignedWordQuotientAgreement.actual_word_quotient _ _).
Qed.
Print Assumptions actual_value.
End DUTDIVWActualValue.
