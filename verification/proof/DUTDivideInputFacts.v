From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require DUTDivideControl MDUDividerPortTransport TypeFlowCertificates ParameterizedRFTransitionCone MDUDividerAbsoluteValue.
Module DUTDivideInputFacts.





Definition frontier:seq(VarOrder.T*fgtyp):=[::(41547%num,Fuint 7);(41549%num,Fuint 64);(41548%num,Fuint 64)].
Definition types:=TypeFlowCertificates.propagate_node_types MDUDividerPortBindings.MDUDividerPortBindings.nodes(TypeFlowCertificates.frontier_type_table frontier).
Lemma checked:TypeFlowCertificates.check_type_targets[::44444%num](Fuint 64)types=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque MDUDividerPortBindings.MDUDividerPortBindings.nodes.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma formatted_type:TE.vtyp 44444%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 have Check:=checked. unfold types in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier MDUDividerPortBindings.MDUDividerPortBindings.nodes[::44444%num](Fuint 64)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view));[| |exact Check|by left].
 - repeat(apply List.Forall_cons;[apply MDUInputPorts.MDUInputPorts.field_type;cbn[MDUInputPorts.MDUInputPorts.fields List.In];tauto|]). constructor.
 - apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
   exact(MDUDividerPortTransport.MDUDividerPortTransport.actual_nodes view).
Qed.
Theorem full_width_divisor tag:
 List.In tag[::4;5;6;7] ->Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Member Function.
 have Selected:List.In tag DUTDivideControl.DUTDivideControl.tags /\DUTDivideControl.DUTDivideControl.word tag=false.
 { unfold DUTDivideControl.DUTDivideControl.tags,DUTDivideControl.DUTDivideControl.word. repeat(destruct Member as[Same|Member];[subst tag;split;[cbn[List.In];tauto|reflexivity]|]). contradiction. }
 have Control:=DUTDivideControl.DUTDivideControl.control_value view tag 44427%num(DUTDivideControl.DUTDivideControl.word tag)(proj1 Selected)Function ltac:(cbn[DUTDivideControl.DUTDivideControl.fields List.In];tauto).
 rewrite(proj2 Selected)in Control.
 have LT:=formatted_type.
 have RT:=MDUInputPorts.MDUInputPorts.field_type view 41548%num(Fuint 64)ltac:(cbn[MDUInputPorts.MDUInputPorts.fields List.In];tauto).
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44387%num(@Emux VarOrder.T(@Eref VarOrder.T 44427%num)(@Eref VarOrder.T 44444%num)(@Eref VarOrder.T 41548%num))ltac:(apply MDUDividerPortBindings.MDUDividerPortBindings.pending;cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT RT !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Control in Value.
 change(Store.acc 44387%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(zext 0(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 rewrite zext0 in Value.
 have Port:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44388%num 44387%num 64 ltac:(apply MDUDividerPortBindings.MDUDividerPortBindings.pending;cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)(MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.divisor_port_type view).
 by rewrite Port Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End Actual.
Print Assumptions full_width_divisor.
End DUTDivideInputFacts.
