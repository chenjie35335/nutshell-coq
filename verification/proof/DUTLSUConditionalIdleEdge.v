From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic ActualFlatEdgeView ActualRegisterLane DUTLSUOwnerStateBindings DUTLSUNonAtomicIdle DUTLSUNonAtomicInput DUTLSUInactiveRequests SevenBitProjection DUTLSUFunctionWidthBindings.
Module DUTLSUConditionalIdleEdge.


Lemma initial_known l : DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.reg l \in nut_initial_known.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma pending_frame l : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets
 (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.reg l)) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known _ Member
 (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known l))).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma current_carry choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) l :
 Store.acc (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.reg l) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) =
 Store.acc (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.reg l) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
Proof.
 have Carry := ActualRegisterLane.ActualRegisterLane.lane_current_carry after
 (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.reg l) (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.width l)
 (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.clock l)
 (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.decl_prefix l)
 (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.decl_suffix l)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)
 (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.decl_split l)
 (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.decl_after l) (pending_frame l).
 exact Carry.
Qed.
Lemma input_function choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 41569%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 7966%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
 - apply DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.member_pending.
   cbn [DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.statements List.In];tauto.
 - apply DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.wire_type.
   cbn [DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.wires List.In];tauto.
Qed.
Theorem idle_next {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (44938%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false;false;false] ->
 (is_zero(Store.acc 41573%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 nth false(firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 7966%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))5=false) ->
 Store.acc (44938%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false;false;false].
Proof.
 intros Idle NonAtomic.
 have Requests:Store.acc 44968%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
 Store.acc 44989%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
 Store.acc 44996%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
 { case Active:(is_zero(Store.acc 41573%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))).
   - exact (DUTLSUInactiveRequests.DUTLSUInactiveRequests.inactive_requests view Active).
   - have Clear:=NonAtomic Active.
     have [b0 [b1 [b2 [b3 [b4 [b6 Function]]]]]]:=SevenBitProjection.SevenBitProjection.fit7_bit5_clear _ Clear.
     have Input:=input_function choices phase previous inputs states view.
     rewrite Function in Input.
     exact (DUTLSUNonAtomicInput.DUTLSUNonAtomicInput.non_atomic_requests choices phase previous inputs states view b0 b1 b2 b3 b4 b6 Input). }
 have [A [LR SC]]:=Requests.
 have [Typ Node] := DUTLSUNonAtomicIdle.DUTLSUNonAtomicIdle.idle_non_atomic_node choices phase previous inputs states view Idle A LR SC.
 have [word [Value Next]] := ActualRegisterLane.ActualRegisterLane.lane_driver_value view
 (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.reg DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.OwnerState)
 3 (41575%num)
 (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.decl_prefix DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.OwnerState)
 (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.decl_suffix DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.OwnerState)
 (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.drive_prefix DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.OwnerState)
 (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.drive_suffix DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.OwnerState)
 (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.drive_body DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.OwnerState)
 (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.decl_split DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.OwnerState)
 (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.drive_split DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.OwnerState)
 (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.reg_member DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.OwnerState)
 (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.decl_before DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.OwnerState)
 (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.decl_after DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.OwnerState)
 (DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.drive_after DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.OwnerState).
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.drive_body
 LoFormalExpr.LoFormalExpr.formal_value LoFormalExpr.LoFormalExpr.formal_value_at LoFirrtl.type_of_fexpr] in Value.
 rewrite Typ Node in Value.
 rewrite !subnn !zext0 if_same in Value.
 inversion Value; subst word; exact Next.
Qed.
Theorem idle_preserved choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc (44938%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before))=[::false;false;false] ->
 (is_zero(Store.acc 41573%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)))=false ->
 nth false(firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 7966%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before))))5=false) ->
 Store.acc (44938%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::false;false;false].
Proof.
 intros Idle NonAtomic.
 rewrite (current_carry _ _ _ _ _ _ _ _ before after DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.OwnerState).
 exact (idle_next before Idle NonAtomic).
Qed.
Print Assumptions idle_preserved.
End DUTLSUConditionalIdleEdge.
