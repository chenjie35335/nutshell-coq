From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CacheFakePendingFlagControl CacheFakePendingFlagFrontier CacheFakeProtocolBindings.
Module CacheFakePendingFlagStep.




Local Opaque NutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids TE.vtyp.
Theorem actual_next {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)s already need:
 Store.acc 5591%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.word s ->
 Store.acc 5585%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::already] ->
 Store.acc 5587%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::need] ->
 exists flush high valid ready,
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.frontier s already need flush high valid ready) /\
 Store.acc 5587%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::if ~~is_zero(Store.acc 157%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then false else NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.next_need s need flush] /\
 Store.acc 5585%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::if ~~is_zero(Store.acc 157%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then false else NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.next_already s already valid ready].
Proof.
 move=>State Already Need.
 have[flush[high[valid[ready Frontier]]]]:=CacheFakePendingFlagFrontier.CacheFakePendingFlagFrontier.actual_frontier view s already need State Already Need.
 have [T5587 V5587]:=NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.actual_control view s already need flush high valid ready 5586%num(Fuint 1)([::NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.next_need s need flush]) Frontier ltac:(cbn[NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.targets List.In];tauto).
 have [word5587[Value5587 Next5587]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 5587%num 1 158%num
CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_decl_prefix CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_decl_suffix CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_drive_prefix CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_drive_suffix CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_driver_body CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_decl_split CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_drive_split CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_reg_member CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_decl_before CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_decl_after CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_driver_body choices phase [::](LoFormalExpr.LoFormalExpr.ConnectionBody 5587%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value5587.
 unfold CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_driver_body in Value5587. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value5587. cbn[LoFirrtl.type_of_fexpr]in Value5587. rewrite T5587 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value5587.
 rewrite V5587 in Value5587.
 have Result5587:Store.acc 5587%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::if ~~is_zero(Store.acc 157%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) then false else NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.next_need s need flush].
 { rewrite Next5587. inversion Value5587;subst word5587. destruct(NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.next_need s need flush);destruct(is_zero(Store.acc 157%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity. }
 have [T5585 V5585]:=NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.actual_control view s already need flush high valid ready 5584%num(Fuint 1)([::NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.next_already s already valid ready]) Frontier ltac:(cbn[NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.targets List.In];tauto).
 have [word5585[Value5585 Next5585]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 5585%num 1 158%num
CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_prefix CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_suffix CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_drive_prefix CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_drive_suffix CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_driver_body CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_split CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_drive_split CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_reg_member CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_before CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_after CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_driver_body choices phase [::](LoFormalExpr.LoFormalExpr.ConnectionBody 5585%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value5585.
 unfold CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_driver_body in Value5585. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value5585. cbn[LoFirrtl.type_of_fexpr]in Value5585. rewrite T5585 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value5585.
 rewrite V5585 in Value5585.
 have Result5585:Store.acc 5585%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::if ~~is_zero(Store.acc 157%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) then false else NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.next_already s already valid ready].
 { rewrite Next5585. inversion Value5585;subst word5585. destruct(NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.next_already s already valid ready);destruct(is_zero(Store.acc 157%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity. }
 exists flush,high,valid,ready. exact(conj Frontier(conj Result5587 Result5585)).
Qed.
Print Assumptions actual_next.
End CacheFakePendingFlagStep.
