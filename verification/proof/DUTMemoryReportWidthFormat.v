From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTLSURequestSize DUTMemoryReportWidthMap DUTMemoryReportWidthBindings DUTMemoryReportWidthCapture DUTMemoryReportWidthEdge MemoryQueueControlStep RFWriteCone ALUWritebackPipelineContracts.
Module DUTMemoryReportWidthFormat.

Lemma zero_fits : firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (zeros 7)=zeros 7.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoCircuit.LoCircuit.fit.
Lemma next_width {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 let s:=firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view) in
 Store.acc (5%num) (firrtl.LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero (Store.acc (2%num) s) then
 firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (if is_zero (Store.acc (1835%num) s)
 then (if is_zero (Store.acc (1852%num) s) then Store.acc (5%num) s else Store.acc (1851%num) s)
 else Store.acc (1834%num) s) else zeros 7.
Proof.
 cbn zeta.
 have [Typ Node]:=DUTMemoryReportWidthCapture.DUTMemoryReportWidthCapture.capture_nodes choices phase previous inputs states view.
 have [word [Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view
 (5%num) 7 (60%num)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_prefix DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_suffix DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.drive_prefix DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.drive_suffix DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.drive_body DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_split DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.drive_split DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.reg_member DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_before DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_after DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.drive_after DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width).
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.drive_body DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width) choices phase [::]
 (LoFormalExpr.LoFormalExpr.ConnectionBody (5%num))
 (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 unfold DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.drive_body in Value.
 rewrite RFWriteCone.RFWriteCone.value_mux in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite Typ !RFWriteCone.RFWriteCone.value_ref MemoryQueueControlStep.MemoryQueueControlStep.value_constant in Value.
 rewrite ?size_zeros ?subnn ?zext0 in Value.
 rewrite Node in Value.
 case Normal:(is_zero (Store.acc (2%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))).
 - rewrite Normal in Value. cbn in Value.
   have Equal:=Some_inj Value. rewrite <-Equal in Next.
   rewrite Next ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent. reflexivity.
 - rewrite Normal in Value. cbn in Value.
   have Equal:=Some_inj Value. rewrite <-Equal in Next.
   rewrite Next zero_fits. reflexivity.
Qed.
Theorem decoded_width_edge choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 exists a b,
 let s:=firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state before) in
 Store.acc (101%num) s=[::a;b;false] /\
 Store.acc (5%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=
 if is_zero (Store.acc (2%num) s) then
 firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (if is_zero (Store.acc (1835%num) s)
 then (if is_zero (Store.acc (1852%num) s) then Store.acc (5%num) s
 else from_nat 7 (DUTMemoryReportWidthMap.DUTMemoryReportWidthMap.bits_width a b))
 else from_nat 7 (DUTMemoryReportWidthMap.DUTMemoryReportWidthMap.bits_width a b)) else zeros 7.
Proof.
 have [a [b [_ Size]]]:=DUTLSURequestSize.DUTLSURequestSize.actual_size_two_bits choices p0 older i0 s0 before.
 have [Write Read]:=DUTMemoryReportWidthMap.DUTMemoryReportWidthMap.actual_width_maps before a b Size.
 exists a,b. cbn zeta. split; first exact Size.
 rewrite (DUTMemoryReportWidthEdge.DUTMemoryReportWidthEdge.current_carry choices p0 p1 older i0 s0 i1 s1 before after DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width).
 rewrite (next_width before) Write Read. reflexivity.
Qed.
Print Assumptions next_width.
Print Assumptions decoded_width_edge.
End DUTMemoryReportWidthFormat.
