From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require DUTMemoryRequestPipelineRegisters.
Module DUTMemoryRequestPipelineRegistersCarry.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma initial_known l :DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg l \in nut_initial_known.
Proof. destruct l;vm_compute;reflexivity. Qed.
Lemma pending_frame l :all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg l))(LoCircuit.LoCircuit.pending lo_module_0_stmts)=true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact(nut_pending_targets_disjoint_initial_known _ Member(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _(initial_known l))).
Qed.
Lemma next_width {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)l :
 size(Store.acc(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg l)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width l.
Proof.
 have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.clock l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_prefix l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_suffix l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.drive_prefix l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.drive_suffix l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.drive_body l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_split l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.drive_split l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg_member l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_before l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_after l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.drive_after l).
 by rewrite Next ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma current_carry choices p0 p1 older i0 s0 i1 s1(before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)l :
 Store.acc(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg l)(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg l)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
Proof.
 exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry after
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.clock l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_prefix l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_suffix l)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.ActualFlatEdgeView.view_root before)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_split l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_after l)
 (pending_frame l)).
Qed.
Lemma current_width choices p0 p1 older i0 s0 i1 s1(before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)l :
 size(Store.acc(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg l)(ActualRegisterLane.ActualRegisterLane.lane_store after))=DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width l.
Proof. rewrite(current_carry _ _ _ _ _ _ _ _ before after l). exact(next_width before l). Qed.
Print Assumptions current_width.
End DUTMemoryRequestPipelineRegistersCarry.
