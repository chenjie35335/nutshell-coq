From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane WBUControlBindings
 WBUControlFields RFWriteCone LoExpressionFacts.
Module WBUValidCycle.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac cmember := cbn [WBUControlBindings.WBUControlBindings.control_equation_statements List.In]; tauto.
Ltac ctype := apply WBUControlFields.WBUControlFields.control_type; cbn [WBUControlBindings.WBUControlBindings.control_frontier List.In]; tauto.
Lemma valid_next_on_unflushed_fire {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (8256%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 is_zero (Store.acc (1297%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = true ->
 is_zero (Store.acc (8320%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = true ->
 Store.acc (7568%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::true].
Proof.
 move=> Enable NoReset NoFlush.
 have RegType : TE.vtyp (7568%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 by ctype.
 have EnableMember : List.In lo_module_0_stmt_56112 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply WBUControlBindings.WBUControlBindings.control_equation_pending. cmember. }
 have FireMember : List.In lo_module_0_stmt_56109 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply WBUControlBindings.WBUControlBindings.control_equation_pending. cmember. }
 have EnableEq := ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8256%num)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8318%num)) (@Eref VarOrder.T (7952%num))) EnableMember.
 have FireEq := ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8322%num)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8318%num)) (@Eref VarOrder.T (7952%num))) FireMember.
 have [_ EnableValue] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ EnableEq Logic.eq_refl.
 have [_ FireValue] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ FireEq Logic.eq_refl.
 have FireSame : Store.acc (8322%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (8256%num) (ActualRegisterLane.ActualRegisterLane.lane_store view).
 { by rewrite FireValue EnableValue. }
 have FireActive : is_zero (Store.acc (8322%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = false by rewrite FireSame Enable.
 have DefaultMember : List.In lo_module_0_stmt_56108 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply WBUControlBindings.WBUControlBindings.control_equation_pending. cmember. }
 have SetMember : List.In lo_module_0_stmt_56110 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply WBUControlBindings.WBUControlBindings.control_equation_pending. cmember. }
 have FlushMember : List.In lo_module_0_stmt_56111 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply WBUControlBindings.WBUControlBindings.control_equation_pending. cmember. }
 have DefaultEq := ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8321%num)
 (@Emux VarOrder.T (@Econst VarOrder.T (Fuint 1) [::true]) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (7568%num))) DefaultMember.
 have DefaultType := proj1 DefaultEq. cbn [LoFirrtl.type_of_fexpr] in DefaultType.
 rewrite RegType in DefaultType. change (TE.vtyp (8321%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1) in DefaultType.
 have SetEq := ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8319%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (8322%num)) (@Econst VarOrder.T (Fuint 1) [::true]) (@Eref VarOrder.T (8321%num))) SetMember.
 have [SetType SetValue] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ SetEq Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in SetType. rewrite DefaultType in SetType.
 change (TE.vtyp (8319%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1) in SetType.
 rewrite RFWriteCone.RFWriteCone.value_mux in SetValue. cbn [LoFirrtl.type_of_fexpr] in SetValue.
 rewrite DefaultType !RFWriteCone.RFWriteCone.value_ref FireActive in SetValue.
 change (Store.acc (8319%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true]) in SetValue.
 have FlushEq := ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (7567%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (8320%num)) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (8319%num))) FlushMember.
 have [FlushType FlushValue] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ FlushEq Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in FlushType. rewrite SetType in FlushType.
 change (TE.vtyp (7567%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1) in FlushType.
 rewrite RFWriteCone.RFWriteCone.value_mux in FlushValue. cbn [LoFirrtl.type_of_fexpr] in FlushValue.
 rewrite SetType !RFWriteCone.RFWriteCone.value_ref NoFlush SetValue in FlushValue.
 change (Store.acc (7567%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true]) in FlushValue.
 have [word [Value Next]] := ActualRegisterLane.ActualRegisterLane.lane_driver_value view (7568%num) 1 (1298%num)
 WBUControlBindings.WBUControlBindings.valid_decl_prefix WBUControlBindings.WBUControlBindings.valid_decl_suffix WBUControlBindings.WBUControlBindings.valid_drive_prefix WBUControlBindings.WBUControlBindings.valid_drive_suffix WBUControlBindings.WBUControlBindings.valid_driver_body
 WBUControlBindings.WBUControlBindings.valid_decl_split WBUControlBindings.WBUControlBindings.valid_drive_split WBUControlBindings.WBUControlBindings.valid_reg_member WBUControlBindings.WBUControlBindings.valid_decl_before WBUControlBindings.WBUControlBindings.valid_decl_after WBUControlBindings.WBUControlBindings.valid_drive_after.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value WBUControlBindings.WBUControlBindings.valid_driver_body choices phase [::] (LoFormalExpr.LoFormalExpr.ConnectionBody (7568%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 have Word := Some_inj Value. rewrite -Word in Next.
 unfold WBUControlBindings.WBUControlBindings.valid_driver_body in Next. rewrite RFWriteCone.RFWriteCone.value_mux in Next. cbn [LoFirrtl.type_of_fexpr] in Next.
 rewrite FlushType !RFWriteCone.RFWriteCone.value_ref NoReset FlushValue in Next.
 change (Store.acc (7568%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::true]) in Next. exact Next.
Qed.
Lemma valid_two_views choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 is_zero (Store.acc (8256%num) (ActualRegisterLane.ActualRegisterLane.lane_store before)) = false ->
 is_zero (Store.acc (1297%num) (ActualRegisterLane.ActualRegisterLane.lane_store before)) = true ->
 is_zero (Store.acc (8320%num) (ActualRegisterLane.ActualRegisterLane.lane_store before)) = true ->
 Store.acc (7921%num) (ActualRegisterLane.ActualRegisterLane.lane_store after) = [::true].
Proof.
 move=> Enable NoReset NoFlush.
 have Next := valid_next_on_unflushed_fire before Enable NoReset NoFlush.
 have Carry := ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7568%num) 1 (1298%num) WBUControlBindings.WBUControlBindings.valid_decl_prefix WBUControlBindings.WBUControlBindings.valid_decl_suffix
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (ActualFlatEdgeView.ActualFlatEdgeView.view_root before) WBUControlBindings.WBUControlBindings.valid_decl_split WBUControlBindings.WBUControlBindings.valid_decl_after WBUControlBindings.WBUControlBindings.valid_pending_frame.
 have Connection : Store.acc (7921%num) (ActualRegisterLane.ActualRegisterLane.lane_store after) = LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (7568%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)).
 { apply WBUControlFields.WBUControlFields.control_reference; [cmember|cbn [WBUControlBindings.WBUControlBindings.control_frontier List.In]; tauto]. }
 rewrite Connection Carry Next. reflexivity.
Qed.
Print Assumptions valid_next_on_unflushed_fire.
Print Assumptions valid_two_views.
End WBUValidCycle.
