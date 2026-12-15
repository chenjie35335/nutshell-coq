From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTMemoryReportBindings DUTMemoryReportCone RFWriteCone LoExpressionFacts ALUWritebackPipelineContracts.
Module DUTMemoryReportCapture.


Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoCircuit.LoCircuit.fit.
Ltac report_member := apply DUTMemoryReportCone.DUTMemoryReportCone.member_pending;
 cbn [DUTMemoryReportCone.DUTMemoryReportCone.statements List.In]; tauto.
Ltac report_type := apply DUTMemoryReportCone.DUTMemoryReportCone.wire_type;
 cbn [DUTMemoryReportCone.DUTMemoryReportCone.wires List.In]; tauto.
Theorem capture_nodes choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 let s := firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) in
 TE.vtyp (8%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39 /\
 TE.vtyp (6%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc (8%num) s = firrtl.LoCircuit.LoCircuit.fit (Fuint 39) (if is_zero (Store.acc (1835%num) s)
 then (if is_zero (Store.acc (1852%num) s) then Store.acc (9%num) s else Store.acc (103%num) s)
 else Store.acc (103%num) s) /\
 Store.acc (6%num) s = firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (if is_zero (Store.acc (1852%num) s) then Store.acc (7%num) s else Store.acc (95%num) s).
Proof.
 cbn zeta.
 have T9: TE.vtyp (9%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39 by report_type.
 have T7: TE.vtyp (7%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by report_type.
 have T103: TE.vtyp (103%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39 by report_type.
 have T95: TE.vtyp (95%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by report_type.
 have [T1836 E1836] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1836%num) (@Emux VarOrder.T (@Eref VarOrder.T (1852%num)) (@Eref VarOrder.T (103%num)) (@Eref VarOrder.T (9%num))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1836.
 rewrite ?T9 ?T7 ?T103 ?T95 in T1836.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref in E1836.
 cbn [LoFirrtl.type_of_fexpr] in E1836.
 rewrite ?T9 ?T7 ?T103 ?T95 in E1836.
 cbn in T1836.
 cbn [Nat.max] in E1836.
 rewrite ?subnn ?zext0 in E1836.
 have [T6 E6] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (6%num) (@Emux VarOrder.T (@Eref VarOrder.T (1852%num)) (@Eref VarOrder.T (95%num)) (@Eref VarOrder.T (7%num))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T6.
 rewrite ?T9 ?T7 ?T103 ?T95 ?T1836 in T6.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref in E6.
 cbn [LoFirrtl.type_of_fexpr] in E6.
 rewrite ?T9 ?T7 ?T103 ?T95 ?T1836 in E6.
 cbn in T6.
 cbn [Nat.max] in E6.
 rewrite ?subnn ?zext0 in E6.
 have [T8 E8] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8%num) (@Emux VarOrder.T (@Eref VarOrder.T (1835%num)) (@Eref VarOrder.T (103%num)) (@Eref VarOrder.T (1836%num))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T8.
 rewrite ?T9 ?T7 ?T103 ?T95 ?T1836 ?T6 in T8.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref in E8.
 cbn [LoFirrtl.type_of_fexpr] in E8.
 rewrite ?T9 ?T7 ?T103 ?T95 ?T1836 ?T6 in E8.
 cbn in T8.
 cbn [Nat.max] in E8.
 rewrite ?subnn ?zext0 in E8.
 rewrite E1836 in E8.
 destruct (is_zero (Store.acc (1835%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));
 destruct (is_zero (Store.acc (1852%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));
 cbn in E8,E6; rewrite ?ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in E8; repeat split; assumption.
Qed.
Print Assumptions capture_nodes.
Theorem next_from_node {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) l :
 TE.vtyp (DUTMemoryReportBindings.DUTMemoryReportBindings.next_node l) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint (DUTMemoryReportBindings.DUTMemoryReportBindings.width l) ->
 is_zero (Store.acc (2%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 Store.acc (DUTMemoryReportBindings.DUTMemoryReportBindings.reg l) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (Fuint (DUTMemoryReportBindings.DUTMemoryReportBindings.width l))
 (Store.acc (DUTMemoryReportBindings.DUTMemoryReportBindings.next_node l) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Typ Normal.
 have [word [Value Next]] := ActualRegisterLane.ActualRegisterLane.lane_driver_value view
 (DUTMemoryReportBindings.DUTMemoryReportBindings.reg l)
 (DUTMemoryReportBindings.DUTMemoryReportBindings.width l)
 (DUTMemoryReportBindings.DUTMemoryReportBindings.clock l)
 (DUTMemoryReportBindings.DUTMemoryReportBindings.decl_prefix l)
 (DUTMemoryReportBindings.DUTMemoryReportBindings.decl_suffix l)
 (DUTMemoryReportBindings.DUTMemoryReportBindings.drive_prefix l)
 (DUTMemoryReportBindings.DUTMemoryReportBindings.drive_suffix l)
 (DUTMemoryReportBindings.DUTMemoryReportBindings.drive_body l)
 (DUTMemoryReportBindings.DUTMemoryReportBindings.decl_split l)
 (DUTMemoryReportBindings.DUTMemoryReportBindings.drive_split l)
 (DUTMemoryReportBindings.DUTMemoryReportBindings.reg_member l)
 (DUTMemoryReportBindings.DUTMemoryReportBindings.decl_before l)
 (DUTMemoryReportBindings.DUTMemoryReportBindings.decl_after l)
 (DUTMemoryReportBindings.DUTMemoryReportBindings.drive_after l).
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in Value.
 destruct l; cbn [DUTMemoryReportBindings.DUTMemoryReportBindings.next_node DUTMemoryReportBindings.DUTMemoryReportBindings.width] in Typ;
 cbn [DUTMemoryReportBindings.DUTMemoryReportBindings.drive_body
 LoFormalExpr.LoFormalExpr.formal_value LoFormalExpr.LoFormalExpr.formal_value_at LoFirrtl.type_of_fexpr] in Value;
 rewrite Typ Normal in Value; cbn in Value;
 inversion Value; subst word; rewrite zext0 in Next; exact Next.
Qed.
Print Assumptions next_from_node.


Theorem actual_payload_capture {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (2%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 let s := firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) in
 Store.acc (9%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 39) (if is_zero (Store.acc (1835%num) s)
 then (if is_zero (Store.acc (1852%num) s) then Store.acc (9%num) s else Store.acc (103%num) s)
 else Store.acc (103%num) s) /\
 Store.acc (7%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (if is_zero (Store.acc (1852%num) s) then Store.acc (7%num) s else Store.acc (95%num) s).
Proof.
 move=> Normal. cbn zeta.
 have [Ta [Td [Ea Ed]]] := capture_nodes choices phase previous inputs states view.
 have Na := next_from_node view DUTMemoryReportBindings.DUTMemoryReportBindings.Address Ta Normal.
 have Nd := next_from_node view DUTMemoryReportBindings.DUTMemoryReportBindings.Data Td Normal.
 cbn [DUTMemoryReportBindings.DUTMemoryReportBindings.reg DUTMemoryReportBindings.DUTMemoryReportBindings.width DUTMemoryReportBindings.DUTMemoryReportBindings.next_node] in Na,Nd.
 rewrite Ea ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in Na. rewrite Ed ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in Nd. split; assumption.
Qed.
Print Assumptions actual_payload_capture.
End DUTMemoryReportCapture.
