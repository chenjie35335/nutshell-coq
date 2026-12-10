From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic ActualFlatEdgeView ActualRegisterLane DUTMemoryArbiterStateBindings RFInitializationBase.
Module DUTMemoryArbiterFrame.
Lemma initial_known l : DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.reg l \in nut_initial_known.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma pending_frame l : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets
 (DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.reg l)) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known _ Member
 (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known l))).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma current_carry choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) l :
 Store.acc (DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.reg l) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) =
 Store.acc (DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.reg l) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
Proof.
 have Carry := ActualRegisterLane.ActualRegisterLane.lane_current_carry after
 (DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.reg l) (DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.width l)
 (DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.clock l)
 (DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.decl_prefix l)
 (DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.decl_suffix l)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (ActualFlatEdgeView.ActualFlatEdgeView.view_root before)
 (DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.decl_split l)
 (DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.decl_after l) (pending_frame l).
 exact Carry.
Qed.
Print Assumptions current_carry.
End DUTMemoryArbiterFrame.
