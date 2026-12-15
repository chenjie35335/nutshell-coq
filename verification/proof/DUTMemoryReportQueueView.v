From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTMemoryReportQueueBindings RFWriteCone.
Module DUTMemoryReportQueueView.


Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac report_member := apply DUTMemoryReportQueueBindings.DUTMemoryReportQueueBindings.member_pending;
 cbn [DUTMemoryReportQueueBindings.DUTMemoryReportQueueBindings.statements List.In]; tauto.
Ltac report_type := apply DUTMemoryReportQueueBindings.DUTMemoryReportQueueBindings.wire_type;
 cbn [DUTMemoryReportQueueBindings.DUTMemoryReportQueueBindings.wires List.In]; tauto.
Lemma value_constant typ word store te :
 firrtl.LoCircuit.LoCircuit.value (@Econst VarOrder.T typ word) store te =
 match typ with Fuint width => zext (width-size word) word
 | Fsint width => sext (width-size word) word | _ => word end.
Proof. destruct typ; reflexivity. Qed.
Theorem actual_report_to_queue choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) r w :
 Store.acc (1798%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::r] ->
 Store.acc (1790%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::w] ->
 Store.acc (9294%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::r] /\
 Store.acc (9211%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::w].
Proof.
 move=> Vr Vw.
 have [T1817 E1817] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1817%num) (@Emux VarOrder.T (@Eref VarOrder.T (13%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1817.
 have [T1823 E1823] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1823%num) (@Emux VarOrder.T (@Eref VarOrder.T (11%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1823.
 rewrite ?T1817 in T1823.
 have [T1811 E1811] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1811%num) (@Emux VarOrder.T (@Eref VarOrder.T (13%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (1823%num))) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1811.
 rewrite ?T1817 ?T1823 in T1811.
 have [T1798 E1798] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1798%num) (@Emux VarOrder.T (@Eref VarOrder.T (1808%num)) (@Eref VarOrder.T (1817%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1798.
 rewrite ?T1817 ?T1823 ?T1811 in T1798.
 have [T1790 E1790] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1790%num) (@Emux VarOrder.T (@Eref VarOrder.T (1808%num)) (@Eref VarOrder.T (1811%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1790.
 rewrite ?T1817 ?T1823 ?T1811 ?T1798 in T1790.
 have [T1797 E1797] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1797%num) (@Eref VarOrder.T (1798%num)) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1797.
 rewrite ?T1817 ?T1823 ?T1811 ?T1798 ?T1790 in T1797.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E1797.
 cbn [LoFirrtl.type_of_fexpr] in E1797.
 rewrite ?T1817 ?T1823 ?T1811 ?T1798 ?T1790 ?Vr ?Vw  in E1797.
 have [T991 E991] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (991%num) (@Eref VarOrder.T (1797%num)) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T991.
 rewrite ?T1817 ?T1823 ?T1811 ?T1798 ?T1790 ?T1797 in T991.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E991.
 cbn [LoFirrtl.type_of_fexpr] in E991.
 rewrite ?T1817 ?T1823 ?T1811 ?T1798 ?T1790 ?T1797 ?Vr ?Vw ?E1797 in E991.
 have T992:TE.vtyp (992%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by report_type.
 have E992 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (992%num) (991%num) 1 ltac:(report_member) T992.
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in E992.
 rewrite ?Vr ?Vw ?E1797 ?E991 in E992.
 have T7688:TE.vtyp (7688%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by report_type.
 have E7688 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (7688%num) (992%num) 1 ltac:(report_member) T7688.
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in E7688.
 rewrite ?Vr ?Vw ?E1797 ?E991 ?E992 in E7688.
 have [T8451 E8451] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8451%num) (@Eref VarOrder.T (7688%num)) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T8451.
 rewrite ?T1817 ?T1823 ?T1811 ?T1798 ?T1790 ?T1797 ?T991 ?T992 ?T7688 in T8451.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E8451.
 cbn [LoFirrtl.type_of_fexpr] in E8451.
 rewrite ?T1817 ?T1823 ?T1811 ?T1798 ?T1790 ?T1797 ?T991 ?T992 ?T7688 ?Vr ?Vw ?E1797 ?E991 ?E992 ?E7688 in E8451.
 have T8452:TE.vtyp (8452%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by report_type.
 have E8452 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8452%num) (8451%num) 1 ltac:(report_member) T8452.
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in E8452.
 rewrite ?Vr ?Vw ?E1797 ?E991 ?E992 ?E7688 ?E8451 in E8452.
 have [T8837 E8837] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8837%num) (@Emux VarOrder.T (@Eref VarOrder.T (8452%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T8837.
 rewrite ?T1817 ?T1823 ?T1811 ?T1798 ?T1790 ?T1797 ?T991 ?T992 ?T7688 ?T8451 ?T8452 in T8837.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E8837.
 cbn [LoFirrtl.type_of_fexpr] in E8837.
 rewrite ?T1817 ?T1823 ?T1811 ?T1798 ?T1790 ?T1797 ?T991 ?T992 ?T7688 ?T8451 ?T8452 ?Vr ?Vw ?E1797 ?E991 ?E992 ?E7688 ?E8451 ?E8452 in E8837.
 have T8838:TE.vtyp (8838%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by report_type.
 have E8838 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8838%num) (8837%num) 1 ltac:(report_member) T8838.
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in E8838.
 rewrite ?Vr ?Vw ?E1797 ?E991 ?E992 ?E7688 ?E8451 ?E8452 ?E8837 in E8838.
 have T9294:TE.vtyp (9294%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by report_type.
 have E9294 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (9294%num) (8838%num) 1 ltac:(report_member) T9294.
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in E9294.
 rewrite ?Vr ?Vw ?E1797 ?E991 ?E992 ?E7688 ?E8451 ?E8452 ?E8837 ?E8838 in E9294.
 have [T1789 E1789] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (1789%num) (@Eref VarOrder.T (1790%num)) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T1789.
 rewrite ?T1817 ?T1823 ?T1811 ?T1798 ?T1790 ?T1797 ?T991 ?T992 ?T7688 ?T8451 ?T8452 ?T8837 ?T8838 ?T9294 in T1789.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E1789.
 cbn [LoFirrtl.type_of_fexpr] in E1789.
 rewrite ?T1817 ?T1823 ?T1811 ?T1798 ?T1790 ?T1797 ?T991 ?T992 ?T7688 ?T8451 ?T8452 ?T8837 ?T8838 ?T9294 ?Vr ?Vw ?E1797 ?E991 ?E992 ?E7688 ?E8451 ?E8452 ?E8837 ?E8838 ?E9294 in E1789.
 have [T983 E983] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (983%num) (@Eref VarOrder.T (1789%num)) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T983.
 rewrite ?T1817 ?T1823 ?T1811 ?T1798 ?T1790 ?T1797 ?T991 ?T992 ?T7688 ?T8451 ?T8452 ?T8837 ?T8838 ?T9294 ?T1789 in T983.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E983.
 cbn [LoFirrtl.type_of_fexpr] in E983.
 rewrite ?T1817 ?T1823 ?T1811 ?T1798 ?T1790 ?T1797 ?T991 ?T992 ?T7688 ?T8451 ?T8452 ?T8837 ?T8838 ?T9294 ?T1789 ?Vr ?Vw ?E1797 ?E991 ?E992 ?E7688 ?E8451 ?E8452 ?E8837 ?E8838 ?E9294 ?E1789 in E983.
 have T984:TE.vtyp (984%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by report_type.
 have E984 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (984%num) (983%num) 1 ltac:(report_member) T984.
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in E984.
 rewrite ?Vr ?Vw ?E1797 ?E991 ?E992 ?E7688 ?E8451 ?E8452 ?E8837 ?E8838 ?E9294 ?E1789 ?E983 in E984.
 have T7684:TE.vtyp (7684%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by report_type.
 have E7684 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (7684%num) (984%num) 1 ltac:(report_member) T7684.
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in E7684.
 rewrite ?Vr ?Vw ?E1797 ?E991 ?E992 ?E7688 ?E8451 ?E8452 ?E8837 ?E8838 ?E9294 ?E1789 ?E983 ?E984 in E7684.
 have [T8443 E8443] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8443%num) (@Eref VarOrder.T (7684%num)) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T8443.
 rewrite ?T1817 ?T1823 ?T1811 ?T1798 ?T1790 ?T1797 ?T991 ?T992 ?T7688 ?T8451 ?T8452 ?T8837 ?T8838 ?T9294 ?T1789 ?T983 ?T984 ?T7684 in T8443.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E8443.
 cbn [LoFirrtl.type_of_fexpr] in E8443.
 rewrite ?T1817 ?T1823 ?T1811 ?T1798 ?T1790 ?T1797 ?T991 ?T992 ?T7688 ?T8451 ?T8452 ?T8837 ?T8838 ?T9294 ?T1789 ?T983 ?T984 ?T7684 ?Vr ?Vw ?E1797 ?E991 ?E992 ?E7688 ?E8451 ?E8452 ?E8837 ?E8838 ?E9294 ?E1789 ?E983 ?E984 ?E7684 in E8443.
 have T8444:TE.vtyp (8444%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by report_type.
 have E8444 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8444%num) (8443%num) 1 ltac:(report_member) T8444.
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in E8444.
 rewrite ?Vr ?Vw ?E1797 ?E991 ?E992 ?E7688 ?E8451 ?E8452 ?E8837 ?E8838 ?E9294 ?E1789 ?E983 ?E984 ?E7684 ?E8443 in E8444.
 have [T8825 E8825] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8825%num) (@Emux VarOrder.T (@Eref VarOrder.T (8444%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(report_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T8825.
 rewrite ?T1817 ?T1823 ?T1811 ?T1798 ?T1790 ?T1797 ?T991 ?T992 ?T7688 ?T8451 ?T8452 ?T8837 ?T8838 ?T9294 ?T1789 ?T983 ?T984 ?T7684 ?T8443 ?T8444 in T8825.
 rewrite ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E8825.
 cbn [LoFirrtl.type_of_fexpr] in E8825.
 rewrite ?T1817 ?T1823 ?T1811 ?T1798 ?T1790 ?T1797 ?T991 ?T992 ?T7688 ?T8451 ?T8452 ?T8837 ?T8838 ?T9294 ?T1789 ?T983 ?T984 ?T7684 ?T8443 ?T8444 ?Vr ?Vw ?E1797 ?E991 ?E992 ?E7688 ?E8451 ?E8452 ?E8837 ?E8838 ?E9294 ?E1789 ?E983 ?E984 ?E7684 ?E8443 ?E8444 in E8825.
 have T8826:TE.vtyp (8826%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by report_type.
 have E8826 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8826%num) (8825%num) 1 ltac:(report_member) T8826.
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in E8826.
 rewrite ?Vr ?Vw ?E1797 ?E991 ?E992 ?E7688 ?E8451 ?E8452 ?E8837 ?E8838 ?E9294 ?E1789 ?E983 ?E984 ?E7684 ?E8443 ?E8444 ?E8825 in E8826.
 have T9211:TE.vtyp (9211%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by report_type.
 have E9211 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (9211%num) (8826%num) 1 ltac:(report_member) T9211.
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in E9211.
 rewrite ?Vr ?Vw ?E1797 ?E991 ?E992 ?E7688 ?E8451 ?E8452 ?E8837 ?E8838 ?E9294 ?E1789 ?E983 ?E984 ?E7684 ?E8443 ?E8444 ?E8825 ?E8826 in E9211.
 destruct r,w; cbn in E9294,E9211; split; assumption.
Qed.
Print Assumptions actual_report_to_queue.
End DUTMemoryReportQueueView.
