From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTLSUPartialFlagBindings DUTLSUPartialFlagTypes ActualRegisterLane ParameterizedRFTransitionCone.
Module DUTLSUPartialFlagStable.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma value_unary op e store te :LoCircuit.LoCircuit.value(@Eprim_unop VarOrder.T op e)store te=LoFirrtl.eunop_op op(LoFirrtl.type_of_fexpr e te)(LoCircuit.LoCircuit.value e store te).
Proof.
 unfold LoCircuit.LoCircuit.value. simpl. destruct(expression_without_memory_preserves_register_store e Store.empty store te)as[word Value]. rewrite Value. reflexivity.
Qed.
Ltac member:=apply DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.member_pending;cbn[DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.statements List.In];tauto.
Ltac typ:=apply DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.wire_type;cbn[DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.wires List.In];tauto.
Section Actual.
Context {choices0 phase0 previous0 inputs0 states0}(v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices0 phase0 previous0 inputs0 states0).
Context {choices1 phase1 previous1 inputs1 states1}(v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices1 phase1 previous1 inputs1 states1).
Hypothesis equal_44959:Store.acc 44959%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44959%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Hypothesis equal_44954:Store.acc 44954%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44954%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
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
 { apply DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.node_type_1. cbn[DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45295%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44959%num)) (@Eref VarOrder.T (45519%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_44959 ?T0_45519 in E0.
 have T1_44959:TE.vtyp 44959%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1 by typ.
 have T1_45519:TE.vtyp 45519%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.node_type_1. cbn[DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45295%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44959%num)) (@Eref VarOrder.T (45519%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_44959 ?T1_45519 in E1.
 rewrite E0 E1.
 rewrite equal_44959 equal_45519.
 reflexivity.
Qed.
Lemma equal_45518:Store.acc 45518%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45518%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45295:TE.vtyp 45295%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.node_type_1. cbn[DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45518%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45295%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45295 in E0.
 have T1_45295:TE.vtyp 45295%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.node_type_1. cbn[DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45518%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45295%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45295 in E1.
 rewrite E0 E1.
 rewrite equal_45295.
 reflexivity.
Qed.
Lemma equal_45517:Store.acc 45517%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45517%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_44954:TE.vtyp 44954%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 7 by typ.
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45517%num((@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (44954%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_44954 in E0.
 have T1_44954:TE.vtyp 44954%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 7 by typ.
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45517%num((@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (44954%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_44954 in E1.
 rewrite E0 E1.
 rewrite equal_44954.
 reflexivity.
Qed.
Lemma equal_45304:Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45518:TE.vtyp 45518%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.node_type_1. cbn[DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.targets_1 List.In];tauto. }
 have T0_45517:TE.vtyp 45517%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.node_type_1. cbn[DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45304%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45518%num)) (@Eref VarOrder.T (45517%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45518 ?T0_45517 in E0.
 have T1_45518:TE.vtyp 45518%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.node_type_1. cbn[DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.targets_1 List.In];tauto. }
 have T1_45517:TE.vtyp 45517%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.node_type_1. cbn[DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45304%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45518%num)) (@Eref VarOrder.T (45517%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45518 ?T1_45517 in E1.
 rewrite E0 E1.
 rewrite equal_45518 equal_45517.
 reflexivity.
Qed.
Theorem same_inputs_same_partial :Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof. exact equal_45304. Qed.
End Actual.
Print Assumptions same_inputs_same_partial.
End DUTLSUPartialFlagStable.
