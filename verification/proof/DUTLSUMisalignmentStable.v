From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTLSUMisalignmentBindings DUTLSUMisalignmentTypes ActualRegisterLane ParameterizedRFTransitionCone.
Module DUTLSUMisalignmentStable.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma value_unary op e store te :LoCircuit.LoCircuit.value(@Eprim_unop VarOrder.T op e)store te=LoFirrtl.eunop_op op(LoFirrtl.type_of_fexpr e te)(LoCircuit.LoCircuit.value e store te).
Proof.
 unfold LoCircuit.LoCircuit.value. simpl. destruct(expression_without_memory_preserves_register_store e Store.empty store te)as[word Value]. rewrite Value. reflexivity.
Qed.
Ltac member:=apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.member_pending;cbn[DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.statements List.In];tauto.
Ltac typ:=apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wire_type;cbn[DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires List.In];tauto.
Section Actual.
Context {choices0 phase0 previous0 inputs0 states0}(v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices0 phase0 previous0 inputs0 states0).
Context {choices1 phase1 previous1 inputs1 states1}(v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices1 phase1 previous1 inputs1 states1).
Hypothesis equal_44959:Store.acc 44959%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44959%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Hypothesis equal_44954:Store.acc 44954%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44954%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Hypothesis equal_44957:Store.acc 44957%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44957%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Hypothesis equal_44941:Store.acc 44941%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44941%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Lemma equal_45519:Store.acc 45519%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45519%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_44954:TE.vtyp 44954%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 7 by typ.
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45519%num((@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (44954%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_44954 in E0.
 have T1_44954:TE.vtyp 44954%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 7 by typ.
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45519%num((@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (44954%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_44954 in E1.
 rewrite E0 E1.
 rewrite equal_44954.
 reflexivity.
Qed.
Lemma equal_45295:Store.acc 45295%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45295%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_44959:TE.vtyp 44959%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1 by typ.
 have T0_45519:TE.vtyp 45519%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45295%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44959%num)) (@Eref VarOrder.T (45519%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_44959 ?T0_45519 in E0.
 have T1_44959:TE.vtyp 44959%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1 by typ.
 have T1_45519:TE.vtyp 45519%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45295%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44959%num)) (@Eref VarOrder.T (45519%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_44959 ?T1_45519 in E1.
 rewrite E0 E1.
 rewrite equal_44959 equal_45519.
 reflexivity.
Qed.
Lemma equal_45301:Store.acc 45301%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45301%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45295:TE.vtyp 45295%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45301%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45295%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45295 in E0.
 have T1_45295:TE.vtyp 45295%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45301%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45295%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45295 in E1.
 rewrite E0 E1.
 rewrite equal_45295.
 reflexivity.
Qed.
Lemma equal_45300:Store.acc 45300%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45300%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_44959:TE.vtyp 44959%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1 by typ.
 have T0_45301:TE.vtyp 45301%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45300%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44959%num)) (@Eref VarOrder.T (45301%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_44959 ?T0_45301 in E0.
 have T1_44959:TE.vtyp 44959%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1 by typ.
 have T1_45301:TE.vtyp 45301%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45300%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44959%num)) (@Eref VarOrder.T (45301%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_44959 ?T1_45301 in E1.
 rewrite E0 E1.
 rewrite equal_44959 equal_45301.
 reflexivity.
Qed.
Lemma equal_45294:Store.acc 45294%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45294%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_44941:TE.vtyp 44941%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1 by typ.
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45294%num((@Eref VarOrder.T (44941%num)))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_44941 in E0.
 have T1_44941:TE.vtyp 44941%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1 by typ.
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45294%num((@Eref VarOrder.T (44941%num)))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_44941 in E1.
 rewrite E0 E1.
 rewrite equal_44941.
 reflexivity.
Qed.
Lemma equal_45299:Store.acc 45299%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45299%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45294:TE.vtyp 45294%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45299%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45294%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45294 in E0.
 have T1_45294:TE.vtyp 45294%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45299%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45294%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45294 in E1.
 rewrite E0 E1.
 rewrite equal_45294.
 reflexivity.
Qed.
Lemma equal_45297:Store.acc 45297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45297%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45300:TE.vtyp 45300%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T0_45299:TE.vtyp 45299%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45297%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45300%num)) (@Eref VarOrder.T (45299%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45300 ?T0_45299 in E0.
 have T1_45300:TE.vtyp 45300%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T1_45299:TE.vtyp 45299%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45297%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45300%num)) (@Eref VarOrder.T (45299%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45300 ?T1_45299 in E1.
 rewrite E0 E1.
 rewrite equal_45300 equal_45299.
 reflexivity.
Qed.
Lemma equal_45319:Store.acc 45319%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45319%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_44954:TE.vtyp 44954%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 7 by typ.
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45319%num((@Eprim_unop VarOrder.T (Uextr 1 0) (@Eref VarOrder.T (44954%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_44954 in E0.
 have T1_44954:TE.vtyp 44954%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 7 by typ.
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45319%num((@Eprim_unop VarOrder.T (Uextr 1 0) (@Eref VarOrder.T (44954%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_44954 in E1.
 rewrite E0 E1.
 rewrite equal_44954.
 reflexivity.
Qed.
Lemma equal_45318:Store.acc 45318%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45318%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45319:TE.vtyp 45319%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 2.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_2. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_2 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45318%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (45319%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45319 in E0.
 have T1_45319:TE.vtyp 45319%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 2.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_2. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_2 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45318%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (45319%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45319 in E1.
 rewrite E0 E1.
 rewrite equal_45319.
 reflexivity.
Qed.
Lemma equal_45311:Store.acc 45311%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45311%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45318:TE.vtyp 45318%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45311%num((@Emux VarOrder.T (@Eref VarOrder.T (45318%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45318 in E0.
 have T1_45318:TE.vtyp 45318%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45311%num((@Emux VarOrder.T (@Eref VarOrder.T (45318%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45318 in E1.
 rewrite E0 E1.
 rewrite equal_45318.
 reflexivity.
Qed.
Lemma equal_45317:Store.acc 45317%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45317%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45319:TE.vtyp 45319%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 2.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_2. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_2 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45317%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (45319%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45319 in E0.
 have T1_45319:TE.vtyp 45319%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 2.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_2. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_2 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45317%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (45319%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45319 in E1.
 rewrite E0 E1.
 rewrite equal_45319.
 reflexivity.
Qed.
Lemma equal_45322:Store.acc 45322%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45322%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_44957:TE.vtyp 44957%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 64 by typ.
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45322%num((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (44957%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_44957 in E0.
 have T1_44957:TE.vtyp 44957%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 64 by typ.
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45322%num((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (44957%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_44957 in E1.
 rewrite E0 E1.
 rewrite equal_44957.
 reflexivity.
Qed.
Lemma equal_45316:Store.acc 45316%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45316%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45322:TE.vtyp 45322%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45316%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45322%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45322 in E0.
 have T1_45322:TE.vtyp 45322%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45316%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45322%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45322 in E1.
 rewrite E0 E1.
 rewrite equal_45322.
 reflexivity.
Qed.
Lemma equal_45310:Store.acc 45310%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45310%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45317:TE.vtyp 45317%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T0_45316:TE.vtyp 45316%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45310%num((@Emux VarOrder.T (@Eref VarOrder.T (45317%num)) (@Eref VarOrder.T (45316%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45317 ?T0_45316 in E0.
 have T1_45317:TE.vtyp 45317%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T1_45316:TE.vtyp 45316%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45310%num((@Emux VarOrder.T (@Eref VarOrder.T (45317%num)) (@Eref VarOrder.T (45316%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45317 ?T1_45316 in E1.
 rewrite E0 E1.
 rewrite equal_45317 equal_45316.
 reflexivity.
Qed.
Lemma equal_45309:Store.acc 45309%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45309%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45311:TE.vtyp 45311%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T0_45310:TE.vtyp 45310%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45309%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45311%num)) (@Eref VarOrder.T (45310%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45311 ?T0_45310 in E0.
 have T1_45311:TE.vtyp 45311%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T1_45310:TE.vtyp 45310%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45309%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45311%num)) (@Eref VarOrder.T (45310%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45311 ?T1_45310 in E1.
 rewrite E0 E1.
 rewrite equal_45311 equal_45310.
 reflexivity.
Qed.
Lemma equal_45315:Store.acc 45315%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45315%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45319:TE.vtyp 45319%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 2.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_2. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_2 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45315%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (45319%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45319 in E0.
 have T1_45319:TE.vtyp 45319%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 2.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_2. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_2 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45315%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (45319%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45319 in E1.
 rewrite E0 E1.
 rewrite equal_45319.
 reflexivity.
Qed.
Lemma equal_45321:Store.acc 45321%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45321%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_44957:TE.vtyp 44957%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 64 by typ.
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45321%num((@Eprim_unop VarOrder.T (Uextr 1 0) (@Eref VarOrder.T (44957%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_44957 in E0.
 have T1_44957:TE.vtyp 44957%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 64 by typ.
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45321%num((@Eprim_unop VarOrder.T (Uextr 1 0) (@Eref VarOrder.T (44957%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_44957 in E1.
 rewrite E0 E1.
 rewrite equal_44957.
 reflexivity.
Qed.
Lemma equal_45314:Store.acc 45314%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45314%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45321:TE.vtyp 45321%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 2.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_2. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_2 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45314%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45321%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45321 in E0.
 have T1_45321:TE.vtyp 45321%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 2.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_2. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_2 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45314%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45321%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45321 in E1.
 rewrite E0 E1.
 rewrite equal_45321.
 reflexivity.
Qed.
Lemma equal_45308:Store.acc 45308%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45308%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45315:TE.vtyp 45315%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T0_45314:TE.vtyp 45314%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45308%num((@Emux VarOrder.T (@Eref VarOrder.T (45315%num)) (@Eref VarOrder.T (45314%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45315 ?T0_45314 in E0.
 have T1_45315:TE.vtyp 45315%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T1_45314:TE.vtyp 45314%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45308%num((@Emux VarOrder.T (@Eref VarOrder.T (45315%num)) (@Eref VarOrder.T (45314%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45315 ?T1_45314 in E1.
 rewrite E0 E1.
 rewrite equal_45315 equal_45314.
 reflexivity.
Qed.
Lemma equal_45307:Store.acc 45307%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45307%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45309:TE.vtyp 45309%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T0_45308:TE.vtyp 45308%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45307%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45309%num)) (@Eref VarOrder.T (45308%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45309 ?T0_45308 in E0.
 have T1_45309:TE.vtyp 45309%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T1_45308:TE.vtyp 45308%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45307%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45309%num)) (@Eref VarOrder.T (45308%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45309 ?T1_45308 in E1.
 rewrite E0 E1.
 rewrite equal_45309 equal_45308.
 reflexivity.
Qed.
Lemma equal_45313:Store.acc 45313%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45313%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45319:TE.vtyp 45319%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 2.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_2. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_2 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45313%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (45319%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45319 in E0.
 have T1_45319:TE.vtyp 45319%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 2.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_2. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_2 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45313%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (45319%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45319 in E1.
 rewrite E0 E1.
 rewrite equal_45319.
 reflexivity.
Qed.
Lemma equal_45320:Store.acc 45320%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45320%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_44957:TE.vtyp 44957%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 64 by typ.
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45320%num((@Eprim_unop VarOrder.T (Uextr 2 0) (@Eref VarOrder.T (44957%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_44957 in E0.
 have T1_44957:TE.vtyp 44957%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 64 by typ.
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45320%num((@Eprim_unop VarOrder.T (Uextr 2 0) (@Eref VarOrder.T (44957%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_44957 in E1.
 rewrite E0 E1.
 rewrite equal_44957.
 reflexivity.
Qed.
Lemma equal_45312:Store.acc 45312%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45312%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45320:TE.vtyp 45320%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 3.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_3. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_3 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45312%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45320%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45320 in E0.
 have T1_45320:TE.vtyp 45320%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 3.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_3. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_3 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45312%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45320%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45320 in E1.
 rewrite E0 E1.
 rewrite equal_45320.
 reflexivity.
Qed.
Lemma equal_45306:Store.acc 45306%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45306%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45313:TE.vtyp 45313%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T0_45312:TE.vtyp 45312%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45306%num((@Emux VarOrder.T (@Eref VarOrder.T (45313%num)) (@Eref VarOrder.T (45312%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45313 ?T0_45312 in E0.
 have T1_45313:TE.vtyp 45313%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T1_45312:TE.vtyp 45312%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45306%num((@Emux VarOrder.T (@Eref VarOrder.T (45313%num)) (@Eref VarOrder.T (45312%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45313 ?T1_45312 in E1.
 rewrite E0 E1.
 rewrite equal_45313 equal_45312.
 reflexivity.
Qed.
Lemma equal_45298:Store.acc 45298%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45298%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45307:TE.vtyp 45307%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T0_45306:TE.vtyp 45306%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45298%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45307%num)) (@Eref VarOrder.T (45306%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45307 ?T0_45306 in E0.
 have T1_45307:TE.vtyp 45307%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T1_45306:TE.vtyp 45306%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45298%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45307%num)) (@Eref VarOrder.T (45306%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45307 ?T1_45306 in E1.
 rewrite E0 E1.
 rewrite equal_45307 equal_45306.
 reflexivity.
Qed.
Lemma equal_45292:Store.acc 45292%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45292%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45298:TE.vtyp 45298%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45292%num((@Eref VarOrder.T (45298%num)))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45298 in E0.
 have T1_45298:TE.vtyp 45298%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45292%num((@Eref VarOrder.T (45298%num)))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45298 in E1.
 rewrite E0 E1.
 rewrite equal_45298.
 reflexivity.
Qed.
Lemma equal_45296:Store.acc 45296%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45296%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45292:TE.vtyp 45292%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45296%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45292%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45292 in E0.
 have T1_45292:TE.vtyp 45292%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45296%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45292%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45292 in E1.
 rewrite E0 E1.
 rewrite equal_45292.
 reflexivity.
Qed.
Lemma equal_45248:Store.acc 45248%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45248%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45297:TE.vtyp 45297%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T0_45296:TE.vtyp 45296%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45248%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45297%num)) (@Eref VarOrder.T (45296%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45297 ?T0_45296 in E0.
 have T1_45297:TE.vtyp 45297%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T1_45296:TE.vtyp 45296%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45248%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45297%num)) (@Eref VarOrder.T (45296%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45297 ?T1_45296 in E1.
 rewrite E0 E1.
 rewrite equal_45297 equal_45296.
 reflexivity.
Qed.
Lemma equal_44972:Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have A0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v0 44972%num 45248%num 1 ltac:(member)ltac:(typ).
 have A1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v1 44972%num 45248%num 1 ltac:(member)ltac:(typ).
 by rewrite A0 A1 equal_45248.
Qed.
Lemma equal_45293:Store.acc 45293%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45293%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45295:TE.vtyp 45295%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T0_45294:TE.vtyp 45294%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45293%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45295%num)) (@Eref VarOrder.T (45294%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45295 ?T0_45294 in E0.
 have T1_45295:TE.vtyp 45295%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T1_45294:TE.vtyp 45294%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45293%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45295%num)) (@Eref VarOrder.T (45294%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45295 ?T1_45294 in E1.
 rewrite E0 E1.
 rewrite equal_45295 equal_45294.
 reflexivity.
Qed.
Lemma equal_45291:Store.acc 45291%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45291%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_44959:TE.vtyp 44959%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1 by typ.
 have T0_45293:TE.vtyp 45293%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45291%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44959%num)) (@Eref VarOrder.T (45293%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_44959 ?T0_45293 in E0.
 have T1_44959:TE.vtyp 44959%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1 by typ.
 have T1_45293:TE.vtyp 45293%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45291%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44959%num)) (@Eref VarOrder.T (45293%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_44959 ?T1_45293 in E1.
 rewrite E0 E1.
 rewrite equal_44959 equal_45293.
 reflexivity.
Qed.
Lemma equal_45290:Store.acc 45290%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45290%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45292:TE.vtyp 45292%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45290%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45292%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45292 in E0.
 have T1_45292:TE.vtyp 45292%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45290%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45292%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45292 in E1.
 rewrite E0 E1.
 rewrite equal_45292.
 reflexivity.
Qed.
Lemma equal_45247:Store.acc 45247%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45247%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45291:TE.vtyp 45291%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T0_45290:TE.vtyp 45290%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45247%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45291%num)) (@Eref VarOrder.T (45290%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45291 ?T0_45290 in E0.
 have T1_45291:TE.vtyp 45291%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T1_45290:TE.vtyp 45290%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1. cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45247%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45291%num)) (@Eref VarOrder.T (45290%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45291 ?T1_45290 in E1.
 rewrite E0 E1.
 rewrite equal_45291 equal_45290.
 reflexivity.
Qed.
Lemma equal_44971:Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have A0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v0 44971%num 45247%num 1 ltac:(member)ltac:(typ).
 have A1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v1 44971%num 45247%num 1 ltac:(member)ltac:(typ).
 by rewrite A0 A1 equal_45247.
Qed.
Theorem same_inputs_same_misalignment :Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store v1) /\
 Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof. exact(conj equal_44972 equal_44971). Qed.
End Actual.
Print Assumptions same_inputs_same_misalignment.
End DUTLSUMisalignmentStable.
