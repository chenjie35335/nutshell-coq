From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic ActualFlatEdgeView ActualRegisterLane DUTMemoryReportFlagsBindings DUTAdd64Cone.
Module DUTMemoryReportFlagsCarry.


Lemma initial_known l : DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.reg l \in nut_initial_known.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma pending_frame l : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.reg l)) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known _ Member
 (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known l))).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma next_width {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) l :
 size (Store.acc (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.reg l)
 (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))= 1.
Proof.
 have [word [Value Next]] := ActualRegisterLane.ActualRegisterLane.lane_driver_value view
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.reg l) (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.width l)
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.clock l)
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_prefix l)
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_suffix l)
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.drive_prefix l)
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.drive_suffix l)
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.drive_body l)
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_split l)
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.drive_split l)
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.reg_member l)
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_before l)
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_after l)
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.drive_after l).
 rewrite Next dut_fit_uint_low size_low. destruct l; reflexivity.
Qed.
Lemma singleton_of_size (word:bits) : size word = 1 -> exists b, word=[::b].
Proof.
 destruct word as [|b tail]; first discriminate.
 destruct tail as [|c rest]; first by move=> _; exists b.
 discriminate.
Qed.
Lemma current_bit choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) l :
 exists bit, Store.acc (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.reg l)
 (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::bit].
Proof.
 have Carry := ActualRegisterLane.ActualRegisterLane.lane_current_carry after
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.reg l) (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.width l)
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.clock l)
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_prefix l)
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_suffix l)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_split l)
 (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_after l) (pending_frame l).
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in Carry.
 have Width := next_width before l. rewrite <-Carry in Width.
 exact (singleton_of_size _ Width).
Qed.
Print Assumptions current_bit.
End DUTMemoryReportFlagsCarry.
