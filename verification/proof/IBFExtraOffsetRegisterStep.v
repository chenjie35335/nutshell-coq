From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel NutCoreStatic.
From NutProof Require IBFExtraOffsetTwoAdvance IBFOffsetRegisterBindings DUTIBFStateBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module IBFExtraOffsetRegisterStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module D:=IBFExtraOffsetTwoAdvance.IBFExtraOffsetTwoAdvance.
Module O:=IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.
Module S:=DUTIBFStateBindings.DUTIBFStateBindings.
Lemma state_initial_known : 51294%num \in nut_initial_known.
Proof. by rewrite /nut_initial_known mem_cat S.state_reg_member orbT. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids.
Lemma state_pending_frame : all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 51294%num)(C.pending lo_module_0_stmts)=true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=>Member.
 exact(nut_pending_targets_disjoint_initial_known 51294%num Member(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ state_initial_known)).
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Theorem actual_next {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)extra b0 b2 b3 iv o0 o1 o2:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(V.view_types view)(A.lane_store view)(D.frontier extra b0 b2 b3 iv o0 o1 o2) ->
 is_zero(Store.acc 46571%num(A.lane_store view))=true ->
 Store.acc 51292%num(C.next_registers(V.view_state view))=from_nat 3 6 /\
 Store.acc 51294%num(C.next_registers(V.view_state view))=from_nat 2 1.
Proof.
 move=>Front Reset. have[[OffsetType Offset][StateType State]]:=D.actual_control view extra b0 b2 b3 iv o0 o1 o2 Front.
 split.
 - have[word[Value Next]]:=A.lane_driver_value view 51292%num 3 46572%num O.offset_decl_prefix O.offset_decl_suffix O.offset_drive_prefix O.offset_drive_suffix O.offset_driver_body O.offset_decl_split O.offset_drive_split O.offset_reg_member O.offset_decl_before O.offset_decl_after O.offset_drive_after.
   rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value O.offset_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51292%num)(A.lane_store view)(V.view_types view)(erefl true))in Value.
   unfold O.offset_driver_body in Value. rewrite P.value_mux in Value.
   cbn[LoFirrtl.type_of_fexpr]in Value. rewrite OffsetType !P.value_ref P.value_literal Reset Offset in Value.
   change(Some(from_nat 3 6)=Some word)in Value. have Word:=Some_inj Value.
   rewrite Next -Word. vm_compute. reflexivity.
 - have[word[Value Next]]:=A.lane_driver_value view 51294%num 2 46572%num S.state_decl_prefix S.state_decl_suffix S.state_drive_prefix S.state_drive_suffix S.state_driver_body S.state_decl_split S.state_drive_split S.state_reg_member S.state_decl_before S.state_decl_after S.state_drive_after.
   rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value S.state_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51294%num)(A.lane_store view)(V.view_types view)(erefl true))in Value.
   unfold S.state_driver_body in Value. rewrite P.value_mux in Value.
   cbn[LoFirrtl.type_of_fexpr]in Value. rewrite StateType !P.value_ref P.value_literal Reset State in Value.
   change(Some(from_nat 2 1)=Some word)in Value. have Word:=Some_inj Value.
   rewrite Next -Word. vm_compute. reflexivity.
Qed.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1)extra b0 b2 b3 iv o0 o1 o2:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(V.view_types before)(A.lane_store before)(D.frontier extra b0 b2 b3 iv o0 o1 o2) ->
 is_zero(Store.acc 46571%num(A.lane_store before))=true ->
 Store.acc 51292%num(A.lane_store after)=from_nat 3 6 /\
 Store.acc 51294%num(A.lane_store after)=from_nat 2 1.
Proof.
 move=>Front Reset. have[Offset State]:=actual_next before extra b0 b2 b3 iv o0 o1 o2 Front Reset.
 split.
 - rewrite(A.lane_current_carry after 51292%num 3 46572%num O.offset_decl_prefix O.offset_decl_suffix(V.view_state before)(V.view_root before)O.offset_decl_split O.offset_decl_after O.offset_pending_frame). exact Offset.
 - rewrite(A.lane_current_carry after 51294%num 2 46572%num S.state_decl_prefix S.state_decl_suffix(V.view_state before)(V.view_root before)S.state_decl_split S.state_decl_after state_pending_frame). exact State.
Qed.
Print Assumptions actual_two_views.
End IBFExtraOffsetRegisterStep.
