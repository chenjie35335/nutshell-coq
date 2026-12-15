From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTMemoryReportFlagsBindings DUTMemoryReportFlags DUTMemoryReportFlagsCarry.
Module DUTMemoryReportFlagsEdge.


Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem flag_next {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) l bit :
 TE.vtyp (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.next_node l) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 Store.acc (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.next_node l) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::bit] ->
 Store.acc (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.reg l) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 [::if is_zero (Store.acc (2%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) then bit else false].
Proof.
 move=> Typ Bits.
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
 destruct l;
 cbn [DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.next_node] in Typ,Bits;
 cbn [DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.drive_body
 LoFormalExpr.LoFormalExpr.formal_value LoFormalExpr.LoFormalExpr.formal_value_at LoFirrtl.type_of_fexpr] in Value.
 all: cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in Value.
 all: rewrite Typ Bits in Value.
 all: destruct (is_zero (Store.acc (2%num)
 (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))) eqn:Normal; rewrite Normal in Value;
 inversion Value; subst word; rewrite Next; reflexivity.
Qed.

Print Assumptions flag_next.

Theorem successful_flag_edge choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 exists r w,
 let s := firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after) in
 let read_request := negb (is_zero (Store.acc (1835%num) s)) in
 let write_request := negb (is_zero (Store.acc (1852%num) s)) in
 let response := negb (is_zero (Store.acc (1808%num) s)) in
 let normal := is_zero (Store.acc (2%num) s) in
 let captured_read := if read_request then true else if write_request then false else r in
 let captured_write := if read_request then false else if write_request then true else w in
 Store.acc (13%num) s=[::r] /\ Store.acc (11%num) s=[::w] /\
 Store.acc (13%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=
 [::if normal then (if response && r then false else captured_read) else false] /\
 Store.acc (11%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=
 [::if normal then (if response && negb r && w then false else captured_write) else false] /\
 Store.acc (1798%num) s=[::response && r] /\
 Store.acc (1790%num) s=[::response && negb r && w].
Proof.
 have [r Vr] := DUTMemoryReportFlagsCarry.DUTMemoryReportFlagsCarry.current_bit choices p0 p1 older i0 s0 i1 s1 before after DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag.
 have [w Vw] := DUTMemoryReportFlagsCarry.DUTMemoryReportFlagsCarry.current_bit choices p0 p1 older i0 s0 i1 s1 before after DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag.
 have [Tr [Tw [Er [Ew [ReportR ReportW]]]]] := DUTMemoryReportFlags.DUTMemoryReportFlags.flag_and_report_nodes choices p1 s0 i1 s1 after r w Vr Vw.
 have Nr := flag_next after DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag _ Tr Er.
 have Nw := flag_next after DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag _ Tw Ew.
 exists r,w. cbn zeta. repeat split; assumption.
Qed.
Print Assumptions successful_flag_edge.
End DUTMemoryReportFlagsEdge.
