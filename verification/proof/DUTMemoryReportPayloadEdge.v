From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic ActualFlatEdgeView ActualRegisterLane DUTMemoryReportBindings DUTMemoryReportCapture.
Module DUTMemoryReportPayloadEdge.


Lemma initial_known l : DUTMemoryReportBindings.DUTMemoryReportBindings.reg l \in nut_initial_known.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma pending_frame l : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets
 (DUTMemoryReportBindings.DUTMemoryReportBindings.reg l)) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known _ Member
 (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known l))).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma current_carry choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) l :
 Store.acc (DUTMemoryReportBindings.DUTMemoryReportBindings.reg l) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) =
 Store.acc (DUTMemoryReportBindings.DUTMemoryReportBindings.reg l) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
Proof.
 have Carry := ActualRegisterLane.ActualRegisterLane.lane_current_carry after
 (DUTMemoryReportBindings.DUTMemoryReportBindings.reg l) (DUTMemoryReportBindings.DUTMemoryReportBindings.width l)
 (DUTMemoryReportBindings.DUTMemoryReportBindings.clock l)
 (DUTMemoryReportBindings.DUTMemoryReportBindings.decl_prefix l)
 (DUTMemoryReportBindings.DUTMemoryReportBindings.decl_suffix l)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)
 (DUTMemoryReportBindings.DUTMemoryReportBindings.decl_split l)
 (DUTMemoryReportBindings.DUTMemoryReportBindings.decl_after l) (pending_frame l).
 exact Carry.
Qed.
Theorem successful_payload_edge choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero (Store.acc (2%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)))=true ->
 let s := firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before) in
 Store.acc (9%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 39) (if is_zero (Store.acc (1835%num) s)
 then (if is_zero (Store.acc (1852%num) s) then Store.acc (9%num) s else Store.acc (103%num) s)
 else Store.acc (103%num) s) /\
 Store.acc (7%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (if is_zero (Store.acc (1852%num) s) then Store.acc (7%num) s else Store.acc (95%num) s).
Proof.
 move=> Normal. cbn zeta.
 have [Address Data] := DUTMemoryReportCapture.DUTMemoryReportCapture.actual_payload_capture before Normal.
 rewrite (current_carry _ _ _ _ _ _ _ _ before after DUTMemoryReportBindings.DUTMemoryReportBindings.Address).
 rewrite (current_carry _ _ _ _ _ _ _ _ before after DUTMemoryReportBindings.DUTMemoryReportBindings.Data).
 exact (conj Address Data).
Qed.
Print Assumptions successful_payload_edge.
End DUTMemoryReportPayloadEdge.
