From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MDUDividerStateRegister MDUDividerControlActual MDUDividerControlBindings MDUMultiplierResetControl MDUMultiplierResetBindings MDUResetRegisterZero.
Module MDUDividerResetControl.
Theorem actual_reset {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 44393%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have D:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44393%num 41552%num 1
 ltac:(apply MDUDividerControlBindings.MDUDividerControlBindings.pending;cbn[MDUDividerControlBindings.MDUDividerControlBindings.statements List.In];tauto)
 ltac:(apply MDUDividerControlActual.MDUDividerControlActual.field_type;cbn[MDUDividerControlActual.MDUDividerControlActual.fields List.In];tauto).
 have M:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44403%num 41552%num 1
 ltac:(apply MDUMultiplierResetBindings.MDUMultiplierResetBindings.pending;cbn[MDUMultiplierResetBindings.MDUMultiplierResetBindings.statements List.In];tauto)
 ltac:(apply MDUMultiplierResetControl.MDUMultiplierResetControl.field_type;cbn[MDUMultiplierResetControl.MDUMultiplierResetControl.fields List.In];tauto).
 by rewrite D -M(MDUMultiplierResetControl.MDUMultiplierResetControl.actual_reset view).
Qed.
Theorem reset_next_zero {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 44509%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 3.
Proof.
 move=>Reset. have UnitReset:is_zero(Store.acc 44393%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(actual_reset view).
 exact(MDUResetRegisterZero.MDUResetRegisterZero.zero_reset_next view 44509%num 3 44394%num 44393%num 44508%num
 MDUDividerStateRegister.MDUDividerStateRegister.dp MDUDividerStateRegister.MDUDividerStateRegister.ds MDUDividerStateRegister.MDUDividerStateRegister.cp MDUDividerStateRegister.MDUDividerStateRegister.cs
 MDUDividerStateRegister.MDUDividerStateRegister.declaration MDUDividerStateRegister.MDUDividerStateRegister.connection MDUDividerStateRegister.MDUDividerStateRegister.member MDUDividerStateRegister.MDUDividerStateRegister.before MDUDividerStateRegister.MDUDividerStateRegister.after MDUDividerStateRegister.MDUDividerStateRegister.tail UnitReset).
Qed.
Theorem reset_next_idle_output_off choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=zeros 3 /\
 Store.acc 44423%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true] /\
 Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
Proof.
 move=>Reset.
 have State:Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=zeros 3.
 { by rewrite(MDUDividerStateRegister.MDUDividerStateRegister.actual_current choices _ _ _ _ _ _ _ before after)-(MDUDividerStateRegister.MDUDividerStateRegister.actual_next before)(reset_next_zero before Reset). }
 have[valid[terminal[reset[V[T[R[Ready[Out Tail]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control after 0 Logic.eq_refl State.
 exact(conj State(conj Ready Out)).
Qed.
Print Assumptions actual_reset.
Print Assumptions reset_next_zero.
Print Assumptions reset_next_idle_output_off.
End MDUDividerResetControl.
