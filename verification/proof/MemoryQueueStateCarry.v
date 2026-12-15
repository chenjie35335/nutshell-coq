From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic ActualFlatEdgeView ActualRegisterLane MemoryQueueStateBindings DUTAdd64Cone MemoryQueueControlBindings.
Module MemoryQueueStateCarry.


Lemma initial_known l : MemoryQueueStateBindings.MemoryQueueStateBindings.reg l \in nut_initial_known.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma pending_frame l : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets
 (MemoryQueueStateBindings.MemoryQueueStateBindings.reg l)) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known _ Member
 (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known l))).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma next_width {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) l :
 size (Store.acc (MemoryQueueStateBindings.MemoryQueueStateBindings.reg l)
 (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))= 1.
Proof.
 have [word [Value Next]] := ActualRegisterLane.ActualRegisterLane.lane_driver_value view
 (MemoryQueueStateBindings.MemoryQueueStateBindings.reg l) 1
 (MemoryQueueStateBindings.MemoryQueueStateBindings.clock l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_prefix l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_suffix l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.drive_prefix l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.drive_suffix l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.drive_body l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_split l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.drive_split l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.reg_member l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_before l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_after l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.drive_after l).
 by rewrite Next dut_fit_uint_low size_low.
Qed.
Lemma singleton_of_size (word:bits) : size word = 1 -> exists b, word=[::b].
Proof.
 destruct word as [|b tail]; first discriminate.
 destruct tail as [|c rest]; first by move=> _; exists b.
 discriminate.
Qed.
Lemma current_bit choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) l :
 exists bit, Store.acc (MemoryQueueStateBindings.MemoryQueueStateBindings.reg l)
 (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::bit].
Proof.
 have Carry := ActualRegisterLane.ActualRegisterLane.lane_current_carry after
 (MemoryQueueStateBindings.MemoryQueueStateBindings.reg l) 1
 (MemoryQueueStateBindings.MemoryQueueStateBindings.clock l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_prefix l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_suffix l)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_split l)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_after l) (pending_frame l).
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in Carry.
 have Width := next_width before l. rewrite <-Carry in Width.
 exact (singleton_of_size _ Width).
Qed.
Lemma connection_bit {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) MemoryQueueControlBindings.MemoryQueueControlBindings.statements ->
 List.In (sink,Fuint 1) MemoryQueueControlBindings.MemoryQueueControlBindings.wires ->
 exists bit, Store.acc sink (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::bit].
Proof.
 move=> Member Typed.
 have Typ := MemoryQueueControlBindings.MemoryQueueControlBindings.wire_type choices phase previous inputs states view sink 1 Typed.
 have Eq := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source 1
 (MemoryQueueControlBindings.MemoryQueueControlBindings.member_pending _ Member) Typ.
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in Eq.
 have Width : size (Store.acc sink (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))= 1.
 { by rewrite Eq dut_fit_uint_low size_low. }
 exact (singleton_of_size _ Width).
Qed.
Print Assumptions current_bit.
Print Assumptions connection_bit.
End MemoryQueueStateCarry.
