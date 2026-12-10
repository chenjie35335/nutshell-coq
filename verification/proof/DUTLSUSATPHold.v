From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTLSUSATPBindings DUTLSUSATPTypes DUTLSUSATPCarry BooleanNodeZero ParameterizedRFTransitionCone.
Module DUTLSUSATPHold.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let T7967:TE.vtyp 7967%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3.
Proof. apply DUTLSUSATPBindings.DUTLSUSATPBindings.wire_type;cbn[DUTLSUSATPBindings.DUTLSUSATPBindings.wires List.In];tauto. Qed.
Let T8009:TE.vtyp 8009%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTLSUSATPBindings.DUTLSUSATPBindings.wire_type;cbn[DUTLSUSATPBindings.DUTLSUSATPBindings.wires List.In];tauto. Qed.
Let T41814:TE.vtyp 41814%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTLSUSATPTypes.DUTLSUSATPTypes.node_type_1 _ _ _ _ _ view 41814%num(OriginalX0Assertion.nth_list_member _ 0%num DUTLSUSATPTypes.DUTLSUSATPTypes.targets_1 38(erefl true))). Qed.
Let T41813:TE.vtyp 41813%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTLSUSATPTypes.DUTLSUSATPTypes.node_type_1 _ _ _ _ _ view 41813%num(OriginalX0Assertion.nth_list_member _ 0%num DUTLSUSATPTypes.DUTLSUSATPTypes.targets_1 39(erefl true))). Qed.
Let T41812:TE.vtyp 41812%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTLSUSATPTypes.DUTLSUSATPTypes.node_type_1 _ _ _ _ _ view 41812%num(OriginalX0Assertion.nth_list_member _ 0%num DUTLSUSATPTypes.DUTLSUSATPTypes.targets_1 40(erefl true))). Qed.
Let T41788:TE.vtyp 41788%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTLSUSATPTypes.DUTLSUSATPTypes.node_type_1 _ _ _ _ _ view 41788%num(OriginalX0Assertion.nth_list_member _ 0%num DUTLSUSATPTypes.DUTLSUSATPTypes.targets_1 41(erefl true))). Qed.
Let T41542:TE.vtyp 41542%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTLSUSATPTypes.DUTLSUSATPTypes.node_type_1 _ _ _ _ _ view 41542%num(OriginalX0Assertion.nth_list_member _ 0%num DUTLSUSATPTypes.DUTLSUSATPTypes.targets_1 42(erefl true))). Qed.
Let T41543:TE.vtyp 41543%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTLSUSATPBindings.DUTLSUSATPBindings.wire_type;cbn[DUTLSUSATPBindings.DUTLSUSATPBindings.wires List.In];tauto. Qed.
Let T44045:TE.vtyp 44045%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTLSUSATPTypes.DUTLSUSATPTypes.node_type_1 _ _ _ _ _ view 44045%num(OriginalX0Assertion.nth_list_member _ 0%num DUTLSUSATPTypes.DUTLSUSATPTypes.targets_1 24(erefl true))). Qed.
Let T44042:TE.vtyp 44042%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTLSUSATPTypes.DUTLSUSATPTypes.node_type_1 _ _ _ _ _ view 44042%num(OriginalX0Assertion.nth_list_member _ 0%num DUTLSUSATPTypes.DUTLSUSATPTypes.targets_1 25(erefl true))). Qed.
Let T44041:TE.vtyp 44041%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTLSUSATPTypes.DUTLSUSATPTypes.node_type_1 _ _ _ _ _ view 44041%num(OriginalX0Assertion.nth_list_member _ 0%num DUTLSUSATPTypes.DUTLSUSATPTypes.targets_1 30(erefl true))). Qed.
Let T44040:TE.vtyp 44040%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTLSUSATPTypes.DUTLSUSATPTypes.node_type_1 _ _ _ _ _ view 44040%num(OriginalX0Assertion.nth_list_member _ 0%num DUTLSUSATPTypes.DUTLSUSATPTypes.targets_1 31(erefl true))). Qed.
Let T44039:TE.vtyp 44039%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTLSUSATPTypes.DUTLSUSATPTypes.node_type_1 _ _ _ _ _ view 44039%num(OriginalX0Assertion.nth_list_member _ 0%num DUTLSUSATPTypes.DUTLSUSATPTypes.targets_1 32(erefl true))). Qed.
Let T43314:TE.vtyp 43314%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTLSUSATPTypes.DUTLSUSATPTypes.node_type_1 _ _ _ _ _ view 43314%num(OriginalX0Assertion.nth_list_member _ 0%num DUTLSUSATPTypes.DUTLSUSATPTypes.targets_1 33(erefl true))). Qed.
Let T44026:TE.vtyp 44026%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTLSUSATPTypes.DUTLSUSATPTypes.node_type_1 _ _ _ _ _ view 44026%num(OriginalX0Assertion.nth_list_member _ 0%num DUTLSUSATPTypes.DUTLSUSATPTypes.targets_1 34(erefl true))). Qed.
Let T43804:TE.vtyp 43804%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTLSUSATPTypes.DUTLSUSATPTypes.node_type_1 _ _ _ _ _ view 43804%num(OriginalX0Assertion.nth_list_member _ 0%num DUTLSUSATPTypes.DUTLSUSATPTypes.targets_1 35(erefl true))). Qed.
Let T44025:TE.vtyp 44025%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTLSUSATPTypes.DUTLSUSATPTypes.node_type_1 _ _ _ _ _ view 44025%num(OriginalX0Assertion.nth_list_member _ 0%num DUTLSUSATPTypes.DUTLSUSATPTypes.targets_1 36(erefl true))). Qed.
Let T44020:TE.vtyp 44020%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTLSUSATPTypes.DUTLSUSATPTypes.node_type_1 _ _ _ _ _ view 44020%num(OriginalX0Assertion.nth_list_member _ 0%num DUTLSUSATPTypes.DUTLSUSATPTypes.targets_1 37(erefl true))). Qed.
Let T44019:TE.vtyp 44019%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. exact(DUTLSUSATPTypes.DUTLSUSATPTypes.node_type_64 _ _ _ _ _ view 44019%num(OriginalX0Assertion.nth_list_member _ 0%num DUTLSUSATPTypes.DUTLSUSATPTypes.targets_64 168(erefl true))). Qed.
Let T41867:TE.vtyp 41867%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. apply DUTLSUSATPBindings.DUTLSUSATPBindings.wire_type;cbn[DUTLSUSATPBindings.DUTLSUSATPBindings.wires List.In];tauto. Qed.
Let T41971:TE.vtyp 41971%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. exact(DUTLSUSATPTypes.DUTLSUSATPTypes.node_type_64 _ _ _ _ _ view 41971%num(OriginalX0Assertion.nth_list_member _ 0%num DUTLSUSATPTypes.DUTLSUSATPTypes.targets_64 169(erefl true))). Qed.
Let N41814:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41814%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7967%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]))(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 233(erefl true)).
Let N41813:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41813%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41814%num)) (@Eref VarOrder.T (8009%num)))(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 234(erefl true)).
Let N41788:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41788%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41813%num)) (@Eref VarOrder.T (41812%num)))(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 236(erefl true)).
Let N41542:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41542%num (@Eref VarOrder.T (41788%num))(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 237(erefl true)).
Let N44042:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44042%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41543%num)) (@Eref VarOrder.T (44045%num)))(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 220(erefl true)).
Let N44040:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44040%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44042%num)) (@Eref VarOrder.T (44041%num)))(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 226(erefl true)).
Let N43314:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43314%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44040%num)) (@Eref VarOrder.T (44039%num)))(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 228(erefl true)).
Let N43804:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43804%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43314%num)) (@Eref VarOrder.T (44026%num)))(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 230(erefl true)).
Let N44020:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44020%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43804%num)) (@Eref VarOrder.T (44025%num)))(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 232(erefl true)).
Let N41971:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41971%num (@Emux VarOrder.T (@Eref VarOrder.T (44020%num)) (@Eref VarOrder.T (44019%num)) (@Eref VarOrder.T (41867%num)))(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 218(erefl true)).
Theorem lsu_no_satp_write :Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->Store.acc 44020%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> FU.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)41814%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7967%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) N41814(erefl true).
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite T7967 FU in Value.
 have Zero41814:Store.acc 41814%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by exact Value.
 have Zero41813:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)41813%num 41814%num 8009%num T41814 T8009(or_introl Zero41814)N41813.
 have Zero41788:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)41788%num 41813%num 41812%num T41813 T41812(or_introl Zero41813)N41788.
 have[_ Alias41542]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)41542%num (@Eref VarOrder.T (41788%num)) N41542(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Alias41542. cbn[LoFirrtl.type_of_fexpr]in Alias41542.
 rewrite T41788 Zero41788 in Alias41542.
 have Zero41542:Store.acc 41542%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by exact Alias41542.
 have Alias41543:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41543%num 41542%num 1(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 241(erefl true))T41543.
 have Zero41543:Store.acc 41543%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite Alias41543 Zero41542.
 have Zero44042:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)44042%num 41543%num 44045%num T41543 T44045(or_introl Zero41543)N44042.
 have Zero44040:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)44040%num 44042%num 44041%num T44042 T44041(or_introl Zero44042)N44040.
 have Zero43314:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)43314%num 44040%num 44039%num T44040 T44039(or_introl Zero44040)N43314.
 have Zero43804:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)43804%num 43314%num 44026%num T43314 T44026(or_introl Zero43314)N43804.
 exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)44020%num 43804%num 44025%num T43804 T44025(or_introl Zero43804)N44020).
Qed.
Theorem next_satp_word :size(Store.acc 41867%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 ->Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 Store.acc 41867%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 41867%num(ActualRegisterLane.ActualRegisterLane.lane_store view) else zeros 64.
Proof.
 move=> Width FU. have NoWrite:=lsu_no_satp_write FU.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)41971%num (@Emux VarOrder.T (@Eref VarOrder.T (44020%num)) (@Eref VarOrder.T (44019%num)) (@Eref VarOrder.T (41867%num))) N41971(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite T44019 T41867 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NoWrite in Value.
 rewrite ?subnn ?zext0 in Value.
 have Source:Store.acc 41971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 41867%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { change(Store.acc 41971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41867%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value.
   by rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width)in Value. }
 have[word[Driver Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 41867%num 64 41545%num
 (DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.decl_prefix DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.Satp)(DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.decl_suffix DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.Satp)(DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.drive_prefix DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.Satp)(DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.drive_suffix DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.Satp)(DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.drive_body DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.Satp)
 (DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.decl_split DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.Satp)(DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.drive_split DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.Satp)(DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.reg_member DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.Satp)(DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.decl_before DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.Satp)(DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.decl_after DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.Satp)(DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.drive_after DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.Satp).
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.drive_body DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.Satp)choices phase [::](LoFormalExpr.LoFormalExpr.ConnectionBody 41867%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Driver.
 unfold DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.drive_body in Driver. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Driver.
 cbn[LoFirrtl.type_of_fexpr]in Driver. rewrite T41971 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Source in Driver.
 cbn in Driver. rewrite ?zext0 ?cats0 in Driver. have Same:=Some_inj Driver. rewrite -Same in Next. rewrite Next.
 case:(is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width).
Qed.
End Actual.
Theorem next_satp choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 Store.acc 41867%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 41867%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else zeros 64.
Proof. move=> FU. exact(next_satp_word view(DUTLSUSATPCarry.DUTLSUSATPCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.Satp)FU). Qed.
Print Assumptions next_satp.
End DUTLSUSATPHold.
