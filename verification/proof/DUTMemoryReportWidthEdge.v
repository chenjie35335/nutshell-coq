From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic ActualFlatEdgeView ActualRegisterLane DUTMemoryReportWidthBindings DUTMemoryReportWidthCapture.
Module DUTMemoryReportWidthEdge.


Lemma initial_known l : DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.reg l \in nut_initial_known.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma pending_frame l : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.reg l)) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known _ Member
 (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known l))).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma current_carry choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) l :
 Store.acc (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.reg l) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) =
 Store.acc (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.reg l) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
Proof.
 have Carry := ActualRegisterLane.ActualRegisterLane.lane_current_carry after
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.reg l) (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.width l)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.clock l)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_prefix l)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_suffix l)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_split l)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_after l) (pending_frame l).
 exact Carry.
Qed.
Theorem successful_width_edge choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero (Store.acc (2%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)))=true ->
 let s := firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before) in
 Store.acc (5%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (if is_zero (Store.acc (1835%num) s)
 then (if is_zero (Store.acc (1852%num) s) then Store.acc (5%num) s else Store.acc (1851%num) s)
 else Store.acc (1834%num) s).
Proof.
 move=> Normal. cbn zeta.
 rewrite (current_carry _ _ _ _ _ _ _ _ before after DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width).
 exact (DUTMemoryReportWidthCapture.DUTMemoryReportWidthCapture.actual_width_capture before Normal).
Qed.
Print Assumptions successful_width_edge.
End DUTMemoryReportWidthEdge.
