From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTMemoryReportWidthBindings DUTMemoryReportWidthCone RFWriteCone LoExpressionFacts ALUWritebackPipelineContracts.
Module DUTMemoryReportWidthCapture.


Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoCircuit.LoCircuit.fit.
Ltac report_member := apply DUTMemoryReportWidthCone.DUTMemoryReportWidthCone.member_pending;
 cbn [DUTMemoryReportWidthCone.DUTMemoryReportWidthCone.statements List.In]; tauto.
Ltac report_type := apply DUTMemoryReportWidthCone.DUTMemoryReportWidthCone.wire_type;
 cbn [DUTMemoryReportWidthCone.DUTMemoryReportWidthCone.wires List.In]; tauto.
Theorem capture_nodes choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 let s := firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) in
 TE.vtyp (4%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 Store.acc (4%num) s = firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (if is_zero (Store.acc (1835%num) s)
 then (if is_zero (Store.acc (1852%num) s) then Store.acc (5%num) s else Store.acc (1851%num) s)
 else Store.acc (1834%num) s).
Proof.
 cbn zeta.
 have T5: TE.vtyp (5%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 by report_type.
 have T101: TE.vtyp (101%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by report_type.
 have [T1859 E1859] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1859%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (101%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1859.
 rewrite ?T5 ?T101 in T1859.
 cbn in T1859.
 have [T1857 E1857] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1857%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1859%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Econst VarOrder.T (Fuint 1) [:: false]))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1857.
 rewrite ?T5 ?T101 ?T1859 in T1857.
 cbn in T1857.
 have [T1858 E1858] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1858%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (101%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1858.
 rewrite ?T5 ?T101 ?T1859 ?T1857 in T1858.
 cbn in T1858.
 have [T1855 E1855] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1855%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1858%num)) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Eref VarOrder.T (1857%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1855.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 in T1855.
 cbn in T1855.
 have [T1856 E1856] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1856%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (101%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1856.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 in T1856.
 cbn in T1856.
 have [T1853 E1853] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1853%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1856%num)) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Eref VarOrder.T (1855%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1853.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 in T1853.
 cbn in T1853.
 have [T1854 E1854] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1854%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (101%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1854.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 in T1854.
 cbn in T1854.
 have [T1851 E1851] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1851%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1854%num)) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Eref VarOrder.T (1853%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1851.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 in T1851.
 cbn in T1851.
 have [T1845 E1845] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1845%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (101%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1845.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 in T1845.
 cbn in T1845.
 have [T1843 E1843] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1843%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1845%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Econst VarOrder.T (Fuint 1) [:: false]))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1843.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 in T1843.
 cbn in T1843.
 have [T1844 E1844] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1844%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (101%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1844.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 in T1844.
 cbn in T1844.
 have [T1841 E1841] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1841%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1844%num)) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Eref VarOrder.T (1843%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1841.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 ?T1844 in T1841.
 cbn in T1841.
 have [T1842 E1842] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1842%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (101%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1842.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 ?T1844 ?T1841 in T1842.
 cbn in T1842.
 have [T1839 E1839] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1839%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1842%num)) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Eref VarOrder.T (1841%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1839.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 ?T1844 ?T1841 ?T1842 in T1839.
 cbn in T1839.
 have [T1840 E1840] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1840%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (101%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1840.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 ?T1844 ?T1841 ?T1842 ?T1839 in T1840.
 cbn in T1840.
 have [T1834 E1834] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1834%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1840%num)) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Eref VarOrder.T (1839%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1834.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 ?T1844 ?T1841 ?T1842 ?T1839 ?T1840 in T1834.
 cbn in T1834.
 have [T1833 E1833] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1833%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1852%num)) (@Eref VarOrder.T (1851%num)) (@Eref VarOrder.T (5%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1833.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 ?T1844 ?T1841 ?T1842 ?T1839 ?T1840 ?T1834 in T1833.
 cbn in T1833.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref in E1833.
 cbn [LoFirrtl.type_of_fexpr] in E1833.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 ?T1844 ?T1841 ?T1842 ?T1839 ?T1840 ?T1834 in E1833.
 cbn [Nat.max] in E1833.
 rewrite ?subnn ?zext0 in E1833.
 have [T4 E4] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (4%num) ((@Emux VarOrder.T (@Eref VarOrder.T (1835%num)) (@Eref VarOrder.T (1834%num)) (@Eref VarOrder.T (1833%num)))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T4.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 ?T1844 ?T1841 ?T1842 ?T1839 ?T1840 ?T1834 ?T1833 in T4.
 cbn in T4.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref in E4.
 cbn [LoFirrtl.type_of_fexpr] in E4.
 rewrite ?T5 ?T101 ?T1859 ?T1857 ?T1858 ?T1855 ?T1856 ?T1853 ?T1854 ?T1851 ?T1845 ?T1843 ?T1844 ?T1841 ?T1842 ?T1839 ?T1840 ?T1834 ?T1833 in E4.
 cbn [Nat.max] in E4.
 rewrite ?subnn ?zext0 in E4.
 rewrite E1833 in E4.
 destruct (is_zero (Store.acc (1835%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));
 destruct (is_zero (Store.acc (1852%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));
 cbn in E4; rewrite ?ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in E4; split; assumption.
Qed.
Print Assumptions capture_nodes.
Theorem next_from_node {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) l :
 TE.vtyp (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.next_node l) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.width l) ->
 is_zero (Store.acc (2%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 Store.acc (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.reg l) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (Fuint (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.width l))
 (Store.acc (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.next_node l) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Typ Normal.
 have [word [Value Next]] := ActualRegisterLane.ActualRegisterLane.lane_driver_value view
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.reg l)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.width l)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.clock l)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_prefix l)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_suffix l)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.drive_prefix l)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.drive_suffix l)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.drive_body l)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_split l)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.drive_split l)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.reg_member l)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_before l)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_after l)
 (DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.drive_after l).
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in Value.
 destruct l; cbn [DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.next_node DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.width] in Typ;
 cbn [DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.drive_body
 LoFormalExpr.LoFormalExpr.formal_value LoFormalExpr.LoFormalExpr.formal_value_at LoFirrtl.type_of_fexpr] in Value;
 rewrite Typ Normal in Value; cbn in Value;
 inversion Value; subst word; rewrite zext0 in Next; exact Next.
Qed.
Print Assumptions next_from_node.


Theorem actual_width_capture {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (2%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 let s := firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) in
 Store.acc (5%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (if is_zero (Store.acc (1835%num) s)
 then (if is_zero (Store.acc (1852%num) s) then Store.acc (5%num) s else Store.acc (1851%num) s)
 else Store.acc (1834%num) s).
Proof.
 move=> Normal. cbn zeta.
 have [T E] := capture_nodes choices phase previous inputs states view.
 have N := next_from_node view DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width T Normal.
 cbn [DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.reg DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.width DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.next_node] in N.
 rewrite E ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in N. exact N.
Qed.
Print Assumptions actual_width_capture.
End DUTMemoryReportWidthCapture.
