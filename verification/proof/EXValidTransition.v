From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane EXValidBindings
 EXValidFields RFWriteCone LoExpressionFacts ALUWritebackPipelineContracts DUTAdd64Cone.
Module EXValidTransition.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac cmember := cbn [EXValidBindings.EXValidBindings.control_equation_statements List.In]; tauto.
Ltac ctype := apply EXValidFields.EXValidFields.control_type; cbn [EXValidBindings.EXValidBindings.control_frontier List.In]; tauto.
Lemma valid_next_transition {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (7680%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = (if is_zero(Store.acc (1297%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then
 if is_zero(Store.acc (8381%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then
 if is_zero(Store.acc (8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then
 if is_zero(Store.acc (8384%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then
 LoCircuit.LoCircuit.fit (Fuint 1)(Store.acc (7680%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))
 else [::false] else [::true] else [::false] else [::false]).
Proof.
 have RegType : TE.vtyp (7680%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 by ctype.
 have EnableMember : List.In lo_module_0_stmt_55995 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply EXValidBindings.EXValidBindings.control_equation_pending. cmember. }
 have FireMember : List.In lo_module_0_stmt_55992 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply EXValidBindings.EXValidBindings.control_equation_pending. cmember. }
 have EnableEq := ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8324%num)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8379%num)) (@Eref VarOrder.T (8030%num))) EnableMember.
 have FireEq := ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8383%num)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8379%num)) (@Eref VarOrder.T (8030%num))) FireMember.
 have [_ EnableValue] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ EnableEq Logic.eq_refl.
 have [_ FireValue] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ FireEq Logic.eq_refl.
 have FireSame : Store.acc (8383%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (8324%num) (ActualRegisterLane.ActualRegisterLane.lane_store view).
 { by rewrite FireValue EnableValue. }
 have DefaultMember : List.In lo_module_0_stmt_55991 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply EXValidBindings.EXValidBindings.control_equation_pending. cmember. }
 have SetMember : List.In lo_module_0_stmt_55993 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply EXValidBindings.EXValidBindings.control_equation_pending. cmember. }
 have FlushMember : List.In lo_module_0_stmt_55994 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply EXValidBindings.EXValidBindings.control_equation_pending. cmember. }
 have DefaultEq := ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8382%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (8384%num)) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (7680%num))) DefaultMember.
 have [DefaultType DefaultValue] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ DefaultEq Logic.eq_refl. cbn [LoFirrtl.type_of_fexpr] in DefaultType.
 rewrite RegType in DefaultType. change (TE.vtyp (8382%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1) in DefaultType.
 rewrite RFWriteCone.RFWriteCone.value_mux in DefaultValue. cbn [LoFirrtl.type_of_fexpr] in DefaultValue.
 rewrite RegType !RFWriteCone.RFWriteCone.value_ref in DefaultValue.
 have SetEq := ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8380%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (8383%num)) (@Econst VarOrder.T (Fuint 1) [::true]) (@Eref VarOrder.T (8382%num))) SetMember.
 have [SetType SetValue] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ SetEq Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in SetType. rewrite DefaultType in SetType.
 change (TE.vtyp (8380%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1) in SetType.
 rewrite RFWriteCone.RFWriteCone.value_mux in SetValue. cbn [LoFirrtl.type_of_fexpr] in SetValue.
 rewrite DefaultType !RFWriteCone.RFWriteCone.value_ref FireSame in SetValue.
 have FlushEq := ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (7679%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (8381%num)) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (8380%num))) FlushMember.
 have [FlushType FlushValue] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ FlushEq Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in FlushType. rewrite SetType in FlushType.
 change (TE.vtyp (7679%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1) in FlushType.
 rewrite RFWriteCone.RFWriteCone.value_mux in FlushValue. cbn [LoFirrtl.type_of_fexpr] in FlushValue.
 rewrite SetType !RFWriteCone.RFWriteCone.value_ref in FlushValue.
 have [word [Value Next]] := ActualRegisterLane.ActualRegisterLane.lane_driver_value view (7680%num) 1 (1298%num)
 EXValidBindings.EXValidBindings.valid_decl_prefix EXValidBindings.EXValidBindings.valid_decl_suffix EXValidBindings.EXValidBindings.valid_drive_prefix EXValidBindings.EXValidBindings.valid_drive_suffix EXValidBindings.EXValidBindings.valid_driver_body
 EXValidBindings.EXValidBindings.valid_decl_split EXValidBindings.EXValidBindings.valid_drive_split EXValidBindings.EXValidBindings.valid_reg_member EXValidBindings.EXValidBindings.valid_decl_before EXValidBindings.EXValidBindings.valid_decl_after EXValidBindings.EXValidBindings.valid_drive_after.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value EXValidBindings.EXValidBindings.valid_driver_body choices phase [::] (LoFormalExpr.LoFormalExpr.ConnectionBody (7680%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 have Word := Some_inj Value. rewrite -Word in Next.
 unfold EXValidBindings.EXValidBindings.valid_driver_body in Next. rewrite RFWriteCone.RFWriteCone.value_mux in Next. cbn [LoFirrtl.type_of_fexpr] in Next.
 rewrite FlushType !RFWriteCone.RFWriteCone.value_ref in Next.
 rewrite Next FlushValue SetValue DefaultValue.
 case: (is_zero(Store.acc (1297%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)));
 case: (is_zero(Store.acc (8381%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)));
 case: (is_zero(Store.acc (8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)));
 case: (is_zero(Store.acc (8384%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)));
 cbn -[LoCircuit.LoCircuit.fit zext]; rewrite ?zext0 ?ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent; reflexivity.
Qed.
Lemma valid_transition_two_views choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 Store.acc (8009%num) (ActualRegisterLane.ActualRegisterLane.lane_store after) = (if is_zero(Store.acc (1297%num)(ActualRegisterLane.ActualRegisterLane.lane_store before)) then
 if is_zero(Store.acc (8381%num)(ActualRegisterLane.ActualRegisterLane.lane_store before)) then
 if is_zero(Store.acc (8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store before)) then
 if is_zero(Store.acc (8384%num)(ActualRegisterLane.ActualRegisterLane.lane_store before)) then
 LoCircuit.LoCircuit.fit (Fuint 1)(Store.acc (7680%num)(ActualRegisterLane.ActualRegisterLane.lane_store before))
 else [::false] else [::true] else [::false] else [::false]).
Proof.
 have Next := valid_next_transition before.
 have Carry := ActualRegisterLane.ActualRegisterLane.lane_current_carry after (7680%num) 1 (1298%num) EXValidBindings.EXValidBindings.valid_decl_prefix EXValidBindings.EXValidBindings.valid_decl_suffix
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (ActualFlatEdgeView.ActualFlatEdgeView.view_root before) EXValidBindings.EXValidBindings.valid_decl_split EXValidBindings.EXValidBindings.valid_decl_after EXValidBindings.EXValidBindings.valid_pending_frame.
 have Connection : Store.acc (8009%num) (ActualRegisterLane.ActualRegisterLane.lane_store after) = LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (7680%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)).
 { apply EXValidFields.EXValidFields.control_reference; [cmember|cbn [EXValidBindings.EXValidBindings.control_frontier List.In]; tauto]. }
 rewrite Connection Carry Next.
 case: (is_zero(Store.acc (1297%num)(ActualRegisterLane.ActualRegisterLane.lane_store before)));
 case: (is_zero(Store.acc (8381%num)(ActualRegisterLane.ActualRegisterLane.lane_store before)));
 case: (is_zero(Store.acc (8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store before)));
 case: (is_zero(Store.acc (8384%num)(ActualRegisterLane.ActualRegisterLane.lane_store before)));
 try reflexivity; exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
Qed.
Print Assumptions valid_next_transition.
Print Assumptions valid_transition_two_views.
End EXValidTransition.
