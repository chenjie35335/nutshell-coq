From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTDivideControl MDUDividerPortTransport MDUDividerUnsignedCapture MDUWordResult.
Module DUTUnsignedWordControl.




Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem selected_controls tag:
 List.In tag[::13;15] ->
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 Store.acc 44382%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 Store.acc 44427%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 Store.acc 44385%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 44386%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Member Function.
 have Facts:List.In tag DUTDivideControl.DUTDivideControl.tags /\DUTDivideControl.DUTDivideControl.word tag=true /\DUTDivideControl.DUTDivideControl.signed tag=false.
 { repeat(destruct Member as[Same|Member];[subst tag;repeat split;try reflexivity;cbn[DUTDivideControl.DUTDivideControl.tags List.In];tauto|]). contradiction. }
 have Div:=DUTDivideControl.DUTDivideControl.control_value view tag 44382%num true(proj1 Facts)Function ltac:(cbn[DUTDivideControl.DUTDivideControl.fields List.In];tauto).
 have Word:=DUTDivideControl.DUTDivideControl.control_value view tag 44427%num(DUTDivideControl.DUTDivideControl.word tag)(proj1 Facts)Function ltac:(cbn[DUTDivideControl.DUTDivideControl.fields List.In];tauto).
 have Signed:=DUTDivideControl.DUTDivideControl.control_value view tag 44385%num(DUTDivideControl.DUTDivideControl.signed tag)(proj1 Facts)Function ltac:(cbn[DUTDivideControl.DUTDivideControl.fields List.In];tauto).
 rewrite(proj1(proj2 Facts))in Word.
 rewrite(proj2(proj2 Facts))in Signed.
 have Port:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44386%num 44385%num 1 ltac:(apply MDUDividerPortBindings.MDUDividerPortBindings.pending;cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)
 (MDUDividerCaptureFields.MDUDividerCaptureFields.field_type view 44386%num(Fuint 1)ltac:(cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto)).
 repeat split;try assumption. by rewrite Port Signed.
Qed.
Theorem unsigned_signs tag:
 List.In tag[::13;15] ->
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 Store.acc 44879%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 44878%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 44875%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Member Function.
 exact(MDUDividerUnsignedCapture.MDUDividerUnsignedCapture.unsigned_signs view
 (proj2(proj2(proj2(selected_controls tag Member Function))))).
Qed.
Theorem selected_word tag:
 List.In tag[::13;15] ->
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 44425%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Member Function. apply MDUWordResult.MDUWordResult.selected_word.
 exact(proj1(proj2(selected_controls tag Member Function))).
Qed.
End Actual.
Print Assumptions selected_controls.
Print Assumptions unsigned_signs.
Print Assumptions selected_word.
End DUTUnsignedWordControl.
