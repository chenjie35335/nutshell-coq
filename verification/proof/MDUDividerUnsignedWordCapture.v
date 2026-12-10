From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTUnsignedWordControl MDUDividerUnsignedCapture MDUDividerPortTransport MDUDividerRequestData MDUDividerRequestMagnitudes.
Module MDUDividerUnsignedWordCapture.
Module G:=MDUDividerRequestGhost.MDUDividerRequestGhost.
Module A:=MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Theorem same_receipt_unsigned_word choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req tag:
 G.history choices k states tokens stores current ->current=Some req ->
 List.In tag[::13;15] ->Store.acc 41547%num(L.lane_store view)=from_nat 7 tag ->
 Store.acc 44505%num(L.lane_store view)=[::false] /\
 Store.acc 44503%num(L.lane_store view)=[::false] /\
 A.dividend req=to_Zpos(Store.acc 44390%num(L.lane_store view)) /\
 A.divisor req=to_Zpos(Store.acc 44388%num(L.lane_store view)).
Proof.
 move=>Ghost Current Member Function.
 have[_[_[_ Signed]]]:=DUTUnsignedWordControl.DUTUnsignedWordControl.selected_controls view tag Member Function.
 have[PortA[PortB PortSign]]:=MDUDividerPortTransport.MDUDividerPortTransport.same_receipt_ports choices k states tokens stores current previous inputs view req Ghost Current.
 have[SavedA[SavedQ Rest]]:=MDUDividerRequestData.MDUDividerRequestData.history_data choices k states tokens stores current Ghost previous inputs view req Current.
 have[Born At]:=G.history_sources choices k states tokens stores current Ghost req Current.
 destruct Born as[birth[ss[ts[ms[pp[ii[launch_view[History Facts]]]]]]]].
 have Launch:=proj1(proj2 Facts).
 rewrite Launch in PortA,PortB,PortSign,SavedA,SavedQ.
 have LaunchSigned:Store.acc 44386%num(L.lane_store launch_view)=[::false]by rewrite PortSign Signed.
 have[ASign[BSign QSign]]:=MDUDividerUnsignedCapture.MDUDividerUnsignedCapture.unsigned_signs launch_view LaunchSigned.
 rewrite ASign in SavedA. rewrite QSign in SavedQ.
 split;first exact SavedA. split;first exact SavedQ.
 unfold A.dividend,A.divisor. rewrite Launch.
 rewrite(MDUDividerDividendAbsoluteValue.MDUDividerDividendAbsoluteValue.absolute_value launch_view)ASign.
 rewrite(MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.absolute_value launch_view)BSign.
 by rewrite PortA PortB.
Qed.
Print Assumptions same_receipt_unsigned_word.
End MDUDividerUnsignedWordCapture.
