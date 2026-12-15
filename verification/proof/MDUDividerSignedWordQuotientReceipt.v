From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTSignedWordControl MDUDividerSignedQuotientControl MDUDividerPortTransport MDUDividerRequestData.
Module MDUDividerSignedWordQuotientReceipt.



Theorem same_receipt_sign choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 12 ->
 Store.acc 44503%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 [::xorb(msb(Store.acc 44390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(msb(Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) && ~~(Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)==zeros 64)].
Proof.
 move=>Ghost Current Function.
 have[_[_[_ Signed]]]:=DUTSignedWordControl.DUTSignedWordControl.selected_controls view 12 ltac:(cbn[List.In];tauto)Function.
 have[PortA[PortB PortSign]]:=MDUDividerPortTransport.MDUDividerPortTransport.same_receipt_ports choices k states tokens stores current previous inputs view req Ghost Current.
 have[_[SavedQ Rest]]:=MDUDividerRequestData.MDUDividerRequestData.history_data choices k states tokens stores current Ghost previous inputs view req Current.
 have[Born At]:=MDUDividerRequestGhost.MDUDividerRequestGhost.history_sources choices k states tokens stores current Ghost req Current.
 destruct Born as[birth[ss[ts[ms[pp[ii[launch_view[History Facts]]]]]]]].
 have Launch:=proj1(proj2 Facts).
 rewrite Launch in PortA,PortB,PortSign,SavedQ.
 have LaunchSigned:Store.acc 44386%num(ActualRegisterLane.ActualRegisterLane.lane_store launch_view)=[::true]by rewrite PortSign Signed.
 have Source:=MDUDividerSignedQuotientControl.MDUDividerSignedQuotientControl.signed_quotient_sign launch_view LaunchSigned.
 rewrite PortA PortB in Source.
 rewrite SavedQ Source.
 destruct(xorb(msb(Store.acc 44390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(msb(Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) && ~~(Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)==zeros 64));reflexivity.
Qed.
Print Assumptions same_receipt_sign.
End MDUDividerSignedWordQuotientReceipt.
