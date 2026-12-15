From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView DUTMemoryReportFlagsCone RFWriteCone.
Module DUTMemoryReportFlags.


Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac flag_member := apply DUTMemoryReportFlagsCone.DUTMemoryReportFlagsCone.member_pending;
 cbn [DUTMemoryReportFlagsCone.DUTMemoryReportFlagsCone.statements List.In]; tauto.
Ltac flag_type := apply DUTMemoryReportFlagsCone.DUTMemoryReportFlagsCone.wire_type;
 cbn [DUTMemoryReportFlagsCone.DUTMemoryReportFlagsCone.wires List.In]; tauto.
Lemma value_constant typ word store te :
 firrtl.LoCircuit.LoCircuit.value (@Econst VarOrder.T typ word) store te =
 match typ with Fuint width => zext (width-size word) word
 | Fsint width => sext (width-size word) word | _ => word end.
Proof. destruct typ; reflexivity. Qed.
Theorem flag_and_report_nodes choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) r w :
 Store.acc (13%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::r] ->
 Store.acc (11%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::w] ->
 let s := firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) in
 let read_request := negb (is_zero (Store.acc (1835%num) s)) in
 let write_request := negb (is_zero (Store.acc (1852%num) s)) in
 let response := negb (is_zero (Store.acc (1808%num) s)) in
 let captured_read := if read_request then true else if write_request then false else r in
 let captured_write := if read_request then false else if write_request then true else w in
 TE.vtyp (12%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 TE.vtyp (10%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (12%num) s=[::if response && r then false else captured_read] /\
 Store.acc (10%num) s=[::if response && negb r && w then false else captured_write] /\
 Store.acc (1798%num) s=[::response && r] /\
 Store.acc (1790%num) s=[::response && negb r && w].
Proof.
 move=> Vr Vw. cbn zeta.
 have T13: TE.vtyp (13%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by flag_type.
 have T11: TE.vtyp (11%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by flag_type.
 have [T1837 E1837] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1837%num) (@Emux VarOrder.T (@Eref VarOrder.T (1852%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (11%num))) ltac:(flag_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1837.
 rewrite ?T13 ?T11 in T1837.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E1837.
 cbn [LoFirrtl.type_of_fexpr] in E1837.
 rewrite ?T13 ?T11 ?Vr ?Vw  in E1837.
 have [T1838 E1838] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1838%num) (@Emux VarOrder.T (@Eref VarOrder.T (1852%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (13%num))) ltac:(flag_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1838.
 rewrite ?T13 ?T11 ?T1837 in T1838.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E1838.
 cbn [LoFirrtl.type_of_fexpr] in E1838.
 rewrite ?T13 ?T11 ?T1837 ?Vr ?Vw ?E1837 in E1838.
 have [T1818 E1818] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1818%num) (@Emux VarOrder.T (@Eref VarOrder.T (1835%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (1838%num))) ltac:(flag_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1818.
 rewrite ?T13 ?T11 ?T1837 ?T1838 in T1818.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E1818.
 cbn [LoFirrtl.type_of_fexpr] in E1818.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?Vr ?Vw ?E1837 ?E1838 in E1818.
 have [T1812 E1812] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1812%num) (@Emux VarOrder.T (@Eref VarOrder.T (1835%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (1837%num))) ltac:(flag_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1812.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 in T1812.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E1812.
 cbn [LoFirrtl.type_of_fexpr] in E1812.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?Vr ?Vw ?E1837 ?E1838 ?E1818 in E1812.
 have [T1824 E1824] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1824%num) (@Emux VarOrder.T (@Eref VarOrder.T (11%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (1812%num))) ltac:(flag_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1824.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 in T1824.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E1824.
 cbn [LoFirrtl.type_of_fexpr] in E1824.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 ?Vr ?Vw ?E1837 ?E1838 ?E1818 ?E1812 in E1824.
 have [T1823 E1823] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1823%num) (@Emux VarOrder.T (@Eref VarOrder.T (11%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(flag_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1823.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 ?T1824 in T1823.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E1823.
 cbn [LoFirrtl.type_of_fexpr] in E1823.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 ?T1824 ?Vr ?Vw ?E1837 ?E1838 ?E1818 ?E1812 ?E1824 in E1823.
 have [T1819 E1819] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1819%num) (@Emux VarOrder.T (@Eref VarOrder.T (13%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (1818%num))) ltac:(flag_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1819.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 ?T1824 ?T1823 in T1819.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E1819.
 cbn [LoFirrtl.type_of_fexpr] in E1819.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 ?T1824 ?T1823 ?Vr ?Vw ?E1837 ?E1838 ?E1818 ?E1812 ?E1824 ?E1823 in E1819.
 have [T1817 E1817] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1817%num) (@Emux VarOrder.T (@Eref VarOrder.T (13%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(flag_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1817.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 ?T1824 ?T1823 ?T1819 in T1817.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E1817.
 cbn [LoFirrtl.type_of_fexpr] in E1817.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 ?T1824 ?T1823 ?T1819 ?Vr ?Vw ?E1837 ?E1838 ?E1818 ?E1812 ?E1824 ?E1823 ?E1819 in E1817.
 have [T1813 E1813] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1813%num) (@Emux VarOrder.T (@Eref VarOrder.T (13%num)) (@Eref VarOrder.T (1812%num)) (@Eref VarOrder.T (1824%num))) ltac:(flag_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1813.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 ?T1824 ?T1823 ?T1819 ?T1817 in T1813.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E1813.
 cbn [LoFirrtl.type_of_fexpr] in E1813.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 ?T1824 ?T1823 ?T1819 ?T1817 ?Vr ?Vw ?E1837 ?E1838 ?E1818 ?E1812 ?E1824 ?E1823 ?E1819 ?E1817 in E1813.
 have [T1811 E1811] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1811%num) (@Emux VarOrder.T (@Eref VarOrder.T (13%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (1823%num))) ltac:(flag_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1811.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 ?T1824 ?T1823 ?T1819 ?T1817 ?T1813 in T1811.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E1811.
 cbn [LoFirrtl.type_of_fexpr] in E1811.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 ?T1824 ?T1823 ?T1819 ?T1817 ?T1813 ?Vr ?Vw ?E1837 ?E1838 ?E1818 ?E1812 ?E1824 ?E1823 ?E1819 ?E1817 ?E1813 in E1811.
 have [T12 E12] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (12%num) (@Emux VarOrder.T (@Eref VarOrder.T (1808%num)) (@Eref VarOrder.T (1819%num)) (@Eref VarOrder.T (1818%num))) ltac:(flag_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T12.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 ?T1824 ?T1823 ?T1819 ?T1817 ?T1813 ?T1811 in T12.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E12.
 cbn [LoFirrtl.type_of_fexpr] in E12.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 ?T1824 ?T1823 ?T1819 ?T1817 ?T1813 ?T1811 ?Vr ?Vw ?E1837 ?E1838 ?E1818 ?E1812 ?E1824 ?E1823 ?E1819 ?E1817 ?E1813 ?E1811 in E12.
 have [T1798 E1798] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1798%num) (@Emux VarOrder.T (@Eref VarOrder.T (1808%num)) (@Eref VarOrder.T (1817%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(flag_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1798.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 ?T1824 ?T1823 ?T1819 ?T1817 ?T1813 ?T1811 ?T12 in T1798.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E1798.
 cbn [LoFirrtl.type_of_fexpr] in E1798.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 ?T1824 ?T1823 ?T1819 ?T1817 ?T1813 ?T1811 ?T12 ?Vr ?Vw ?E1837 ?E1838 ?E1818 ?E1812 ?E1824 ?E1823 ?E1819 ?E1817 ?E1813 ?E1811 ?E12 in E1798.
 have [T10 E10] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (10%num) (@Emux VarOrder.T (@Eref VarOrder.T (1808%num)) (@Eref VarOrder.T (1813%num)) (@Eref VarOrder.T (1812%num))) ltac:(flag_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T10.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 ?T1824 ?T1823 ?T1819 ?T1817 ?T1813 ?T1811 ?T12 ?T1798 in T10.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E10.
 cbn [LoFirrtl.type_of_fexpr] in E10.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 ?T1824 ?T1823 ?T1819 ?T1817 ?T1813 ?T1811 ?T12 ?T1798 ?Vr ?Vw ?E1837 ?E1838 ?E1818 ?E1812 ?E1824 ?E1823 ?E1819 ?E1817 ?E1813 ?E1811 ?E12 ?E1798 in E10.
 have [T1790 E1790] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1790%num) (@Emux VarOrder.T (@Eref VarOrder.T (1808%num)) (@Eref VarOrder.T (1811%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(flag_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1790.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 ?T1824 ?T1823 ?T1819 ?T1817 ?T1813 ?T1811 ?T12 ?T1798 ?T10 in T1790.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E1790.
 cbn [LoFirrtl.type_of_fexpr] in E1790.
 rewrite ?T13 ?T11 ?T1837 ?T1838 ?T1818 ?T1812 ?T1824 ?T1823 ?T1819 ?T1817 ?T1813 ?T1811 ?T12 ?T1798 ?T10 ?Vr ?Vw ?E1837 ?E1838 ?E1818 ?E1812 ?E1824 ?E1823 ?E1819 ?E1817 ?E1813 ?E1811 ?E12 ?E1798 ?E10 in E1790.
 destruct (is_zero (Store.acc (1835%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));
 destruct (is_zero (Store.acc (1852%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));
 destruct (is_zero (Store.acc (1808%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));
 destruct r,w; cbn in T12,T10,E12,E10,E1798,E1790 |- *; repeat split; assumption.
Qed.
Print Assumptions flag_and_report_nodes.
End DUTMemoryReportFlags.
