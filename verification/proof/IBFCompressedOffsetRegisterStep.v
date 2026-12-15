From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel NutCoreStatic.
From NutProof Require IBFCompressedOffsetAdvance IBFOffsetRegisterBindings DUTIBFStateBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module IBFCompressedOffsetRegisterStep.







Lemma state_initial_known : 51294%num \in nut_initial_known.
Proof. by rewrite /nut_initial_known mem_cat NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_reg_member orbT. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids.
Lemma state_pending_frame : all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 51294%num)(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts)=true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=>Member.
 exact(nut_pending_targets_disjoint_initial_known 51294%num Member(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ state_initial_known)).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_next {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)extra upper b0 b2 b3 iv o0 o1 o2:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.IBFCompressedOffsetAdvance.IBFCompressedOffsetAdvance.frontier extra upper b0 b2 b3 iv o0 o1 o2) ->
 is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 51292%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3(if upper then 6 else 2) /\
 Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 1.
Proof.
 move=>Front Reset. have[[OffsetType Offset][StateType State]]:=NutProof.IBFCompressedOffsetAdvance.IBFCompressedOffsetAdvance.actual_control view extra upper b0 b2 b3 iv o0 o1 o2 Front.
 split.
 - have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51292%num 3 46572%num NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_prefix NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_suffix NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_prefix NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_suffix NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_driver_body NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_split NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_split NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_reg_member NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_before NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_after NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_after.
   rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51292%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value.
   unfold NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_driver_body in Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
   cbn[LoFirrtl.type_of_fexpr]in Value. rewrite OffsetType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Reset Offset in Value.
   change(Some(from_nat 3(if upper then 6 else 2))=Some word)in Value. have Word:=Some_inj Value.
   rewrite Next -Word. destruct upper;vm_compute;reflexivity.
 - have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51294%num 2 46572%num NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_reg_member NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_before NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_after.
   rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51294%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value.
   unfold NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body in Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
   cbn[LoFirrtl.type_of_fexpr]in Value. rewrite StateType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Reset State in Value.
   change(Some(from_nat 2 1)=Some word)in Value. have Word:=Some_inj Value.
   rewrite Next -Word. destruct upper;vm_compute;reflexivity.
Qed.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)extra upper b0 b2 b3 iv o0 o1 o2:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)(NutProof.IBFCompressedOffsetAdvance.IBFCompressedOffsetAdvance.frontier extra upper b0 b2 b3 iv o0 o1 o2) ->
 is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc 51292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 3(if upper then 6 else 2) /\
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 1.
Proof.
 move=>Front Reset. have[Offset State]:=actual_next before extra upper b0 b2 b3 iv o0 o1 o2 Front Reset.
 split.
 - rewrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 51292%num 3 46572%num NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_prefix NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_split NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_after NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_pending_frame). exact Offset.
 - rewrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 51294%num 2 46572%num NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after state_pending_frame). exact State.
Qed.
Print Assumptions actual_two_views.
End IBFCompressedOffsetRegisterStep.
