From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTSignedWordControl MDUDividerSignedCapture MDUDividerPortTransport MDUDividerRequestMagnitudes.
Module MDUDividerSignedWordReceipt.







Theorem same_receipt_signed choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req tag:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 List.In tag[::12;14] ->Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 Store.acc 44505%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::msb(Store.acc 44390%num(ActualRegisterLane.ActualRegisterLane.lane_store view))] /\
 MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend req=to_Zpos(absB(Store.acc 44390%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) /\
 MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req=to_Zpos(absB(Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Ghost Current Member Function.
 have[_[_[_ Signed]]]:=DUTSignedWordControl.DUTSignedWordControl.selected_controls view tag Member Function.
 have[PortA[PortB PortSign]]:=MDUDividerPortTransport.MDUDividerPortTransport.same_receipt_ports choices k states tokens stores current previous inputs view req Ghost Current.
 have[Saved Rest]:=MDUDividerRequestData.MDUDividerRequestData.history_data choices k states tokens stores current Ghost previous inputs view req Current.
 have[Born At]:=MDUDividerRequestGhost.MDUDividerRequestGhost.history_sources choices k states tokens stores current Ghost req Current.
 destruct Born as[birth[ss[ts[ms[pp[ii[launch_view[History Facts]]]]]]]].
 have Launch:=proj1(proj2 Facts).
 rewrite Launch in PortA,PortB,PortSign,Saved.
 have LaunchSigned:Store.acc 44386%num(ActualRegisterLane.ActualRegisterLane.lane_store launch_view)=[::true]by rewrite PortSign Signed.
 have ASign:=MDUDividerSignedCapture.MDUDividerSignedCapture.source_sign launch_view 44390%num 44885%num 44879%num ltac:(cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto)
 (MDUDividerDividendAbsoluteValue.MDUDividerDividendAbsoluteValue.dividend_port_width launch_view)
 ltac:(cbn[MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto)ltac:(cbn[MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto)LaunchSigned.
 have BSign:=MDUDividerSignedCapture.MDUDividerSignedCapture.source_sign launch_view 44388%num 44882%num 44878%num ltac:(cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto)
 (MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.divisor_port_width launch_view)
 ltac:(cbn[MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto)ltac:(cbn[MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto)LaunchSigned.
 rewrite PortA in ASign. rewrite PortB in BSign.
 have AbsoluteA:Store.acc 44873%num(ActualRegisterLane.ActualRegisterLane.lane_store launch_view)=absB(Store.acc 44390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite(MDUDividerDividendAbsoluteValue.MDUDividerDividendAbsoluteValue.absolute_value launch_view)ASign PortA /absB.
   destruct(msb(Store.acc 44390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity. }
 have AbsoluteB:Store.acc 44874%num(ActualRegisterLane.ActualRegisterLane.lane_store launch_view)=absB(Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite(MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.absolute_value launch_view)BSign PortB /absB.
   destruct(msb(Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity. }
 split.
 - rewrite Saved ASign. destruct(msb(Store.acc 44390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
 - unfold MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend,MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor. by rewrite Launch AbsoluteA AbsoluteB.
Qed.
Print Assumptions same_receipt_signed.
End MDUDividerSignedWordReceipt.
