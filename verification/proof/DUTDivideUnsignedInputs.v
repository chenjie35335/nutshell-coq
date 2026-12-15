From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require DUTDivideControl MDUDividerPortTransport TypeFlowCertificates ParameterizedRFTransitionCone MDUDividerAbsoluteValue MDUDividerDividendAbsoluteValue DUTDivideInputFacts.
Module DUTDivideUnsignedInputs.





Definition frontier:seq(VarOrder.T*fgtyp):=[::(41547%num,Fuint 7);(41549%num,Fuint 64);(41548%num,Fuint 64)].
Definition types:=TypeFlowCertificates.propagate_node_types MDUDividerPortBindings.MDUDividerPortBindings.nodes(TypeFlowCertificates.frontier_type_table frontier).
Lemma checked:TypeFlowCertificates.check_type_targets[::44452%num](Fuint 64)types=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque MDUDividerPortBindings.MDUDividerPortBindings.nodes.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma formatted_type:TE.vtyp 44452%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 have Check:=checked. unfold types in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier MDUDividerPortBindings.MDUDividerPortBindings.nodes[::44452%num](Fuint 64)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view));[| |exact Check|by left].
 - repeat(apply List.Forall_cons;[apply MDUInputPorts.MDUInputPorts.field_type;cbn[MDUInputPorts.MDUInputPorts.fields List.In];tauto|]). constructor.
 - apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
   exact(MDUDividerPortTransport.MDUDividerPortTransport.actual_nodes view).
Qed.
Theorem full_width_dividend tag:
 List.In tag[::4;5;6;7] ->Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 Store.acc 44390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Member Function.
 have Selected:List.In tag DUTDivideControl.DUTDivideControl.tags /\DUTDivideControl.DUTDivideControl.word tag=false.
 { unfold DUTDivideControl.DUTDivideControl.tags,DUTDivideControl.DUTDivideControl.word. repeat(destruct Member as[Same|Member];[subst tag;split;[cbn[List.In];tauto|reflexivity]|]). contradiction. }
 have Control:=DUTDivideControl.DUTDivideControl.control_value view tag 44427%num(DUTDivideControl.DUTDivideControl.word tag)(proj1 Selected)Function ltac:(cbn[DUTDivideControl.DUTDivideControl.fields List.In];tauto).
 rewrite(proj2 Selected)in Control.
 have LT:=formatted_type.
 have RT:=MDUInputPorts.MDUInputPorts.field_type view 41549%num(Fuint 64)ltac:(cbn[MDUInputPorts.MDUInputPorts.fields List.In];tauto).
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44389%num(@Emux VarOrder.T(@Eref VarOrder.T 44427%num)(@Eref VarOrder.T 44452%num)(@Eref VarOrder.T 41549%num))ltac:(apply MDUDividerPortBindings.MDUDividerPortBindings.pending;cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT RT !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Control in Value.
 change(Store.acc 44389%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(zext 0(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 rewrite zext0 in Value.
 have Port:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44390%num 44389%num 64 ltac:(apply MDUDividerPortBindings.MDUDividerPortBindings.pending;cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)(MDUDividerDividendAbsoluteValue.MDUDividerDividendAbsoluteValue.dividend_port_type view).
 by rewrite Port Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem full_unsigned tag:
 List.In tag[::5;7] ->Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 Store.acc 44390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 44386%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Member Function.
 have Selected:List.In tag DUTDivideControl.DUTDivideControl.tags /\List.In tag[::4;5;6;7] /\DUTDivideControl.DUTDivideControl.signed tag=false.
 { repeat(destruct Member as[Same|Member];[subst tag;repeat split;try reflexivity;cbn[DUTDivideControl.DUTDivideControl.tags List.In];tauto|]). contradiction. }
 have Left:=full_width_dividend tag(proj1(proj2 Selected))Function.
 have Right:=DUTDivideInputFacts.DUTDivideInputFacts.full_width_divisor view tag(proj1(proj2 Selected))Function.
 have Control:=DUTDivideControl.DUTDivideControl.control_value view tag 44385%num(DUTDivideControl.DUTDivideControl.signed tag)(proj1 Selected)Function ltac:(cbn[DUTDivideControl.DUTDivideControl.fields List.In];tauto).
 rewrite(proj2(proj2 Selected))in Control.
 have Port:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44386%num 44385%num 1 ltac:(apply MDUDividerPortBindings.MDUDividerPortBindings.pending;cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)
 (MDUDividerCaptureFields.MDUDividerCaptureFields.field_type view 44386%num(Fuint 1)ltac:(cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto)).
 split;first exact Left. split;first exact Right. by rewrite Port Control.
Qed.
End Actual.
Print Assumptions full_width_dividend.
Print Assumptions full_unsigned.
End DUTDivideUnsignedInputs.
