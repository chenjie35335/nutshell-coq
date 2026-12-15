From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTDivideUnsignedInputs DUTDivideInputFacts DUTDivideControl MDUDividerPortBindings MDUDividerCaptureFields.
Module DUTDivideSignedInputs.




Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem full_signed tag:
 List.In tag[::4;6] ->Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 Store.acc 44390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 44386%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Member Function.
 have Selected:List.In tag DUTDivideControl.DUTDivideControl.tags /\List.In tag[::4;5;6;7] /\DUTDivideControl.DUTDivideControl.signed tag=true.
 { repeat(destruct Member as[Same|Member];[subst tag;repeat split;try reflexivity;cbn[DUTDivideControl.DUTDivideControl.tags List.In];tauto|]). contradiction. }
 have Left:=DUTDivideUnsignedInputs.DUTDivideUnsignedInputs.full_width_dividend view tag(proj1(proj2 Selected))Function.
 have Right:=DUTDivideInputFacts.DUTDivideInputFacts.full_width_divisor view tag(proj1(proj2 Selected))Function.
 have Control:=DUTDivideControl.DUTDivideControl.control_value view tag 44385%num(DUTDivideControl.DUTDivideControl.signed tag)(proj1 Selected)Function ltac:(cbn[DUTDivideControl.DUTDivideControl.fields List.In];tauto).
 rewrite(proj2(proj2 Selected))in Control.
 have Port:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44386%num 44385%num 1 ltac:(apply MDUDividerPortBindings.MDUDividerPortBindings.pending;cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)
 (MDUDividerCaptureFields.MDUDividerCaptureFields.field_type view 44386%num(Fuint 1)ltac:(cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto)).
 split;first exact Left. split;first exact Right. by rewrite Port Control.
Qed.
End Actual.
Print Assumptions full_signed.
End DUTDivideSignedInputs.
