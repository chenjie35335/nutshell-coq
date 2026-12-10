From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require DUTMemorySavedCPUSelectorBindings RFInitializationBase.
Module DUTMemorySavedCPUSelectorCarry.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma initial_known l :DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.reg l \in nut_initial_known.
Proof. destruct l;vm_compute;reflexivity. Qed.
Lemma pending_frame l :all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.reg l))(LoCircuit.LoCircuit.pending lo_module_0_stmts)=true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact(nut_pending_targets_disjoint_initial_known _ Member(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _(initial_known l))).
Qed.
Lemma next_width {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)l :
 size(Store.acc(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.reg l)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.width l.
Proof.
 have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.reg l)
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.width l)
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.clock l)
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.decl_prefix l)
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.decl_suffix l)
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.drive_prefix l)
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.drive_suffix l)
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.drive_body l)
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.decl_split l)
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.drive_split l)
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.reg_member l)
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.decl_before l)
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.decl_after l)
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.drive_after l).
 by rewrite Next ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma current_carry choices p0 p1 older i0 s0 i1 s1(before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)l :
 Store.acc(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.reg l)(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.reg l)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
Proof.
 exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry after
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.reg l)
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.width l)
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.clock l)
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.decl_prefix l)
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.decl_suffix l)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.ActualFlatEdgeView.view_root before)
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.decl_split l)
 (DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.decl_after l)
 (pending_frame l)).
Qed.
Lemma current_width choices p0 p1 older i0 s0 i1 s1(before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)l :
 size(Store.acc(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.reg l)(ActualRegisterLane.ActualRegisterLane.lane_store after))=DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.width l.
Proof. rewrite(current_carry _ _ _ _ _ _ _ _ before after l). exact(next_width before l). Qed.
Lemma initial_idle choices inputs states l:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 exists state,LoCircuit.LoCircuit.state_at [::]states=Some state /\
 Store.acc(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.reg l)(LoCircuit.LoCircuit.current_values state)=nseq(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.width l)false /\
 Store.acc(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.reg l)(LoCircuit.LoCircuit.next_registers state)=nseq(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.width l)false.
Proof.
 move=> Initialize.
 exact(RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.reg l)(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.width l)(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.clock l)(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.decl_prefix l)(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.decl_suffix l)(erefl _)(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.decl_split l)(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.decl_after l)(pending_frame l)Initialize).
Qed.
Lemma first_edge_idle choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states)l:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 Store.acc(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.reg l)(ActualRegisterLane.ActualRegisterLane.lane_store view)=nseq(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.width l)false.
Proof.
 move=> Initialize.
 have[state[Root[_ Next]]]:=initial_idle choices initial_inputs initial l Initialize.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.reg l)(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.width l)(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.clock l)(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.decl_prefix l)(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.decl_suffix l)state Root(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.decl_split l)(DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.decl_after l)(pending_frame l).
 exact(Logic.eq_trans Carry Next).
Qed.
Print Assumptions current_width.
Print Assumptions first_edge_idle.
End DUTMemorySavedCPUSelectorCarry.
