From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTLSUIdleInputsBindings DUTLSUIdleInputsTypes DUTLSUMisalignmentStable ActualRegisterLane ParameterizedRFTransitionCone.
Module DUTLSUIdleInputsStable.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.member_pending;cbn[DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.statements List.In];tauto.
Ltac typ:=apply DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wire_type;cbn[DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wires List.In];tauto.
Section Actual.
Context {choices0 phase0 previous0 inputs0 states0}(v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices0 phase0 previous0 inputs0 states0).
Context {choices1 phase1 previous1 inputs1 states1}(v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices1 phase1 previous1 inputs1 states1).
Hypothesis Idle0:Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::false;false;false].
Hypothesis Idle1:Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::false;false;false].
Hypothesis equal_7574:Store.acc 7574%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 7574%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Hypothesis equal_7570:Store.acc 7570%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 7570%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Hypothesis equal_7966:Store.acc 7966%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 7966%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Hypothesis equal_41573:Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Lemma guard_true_0:Store.acc 44911%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::true].
Proof.
 have T:TE.vtyp 44938%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 3 by typ.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 44911%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (44938%num))))ltac:(member).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ Node erefl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite T Idle0 in Value. exact Value.
Qed.
Lemma guard_true_1:Store.acc 44911%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::true].
Proof.
 have T:TE.vtyp 44938%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 3 by typ.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 44911%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (44938%num))))ltac:(member).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ Node erefl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite T Idle1 in Value. exact Value.
Qed.
Lemma equal_44911:Store.acc 44911%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44911%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof. by rewrite guard_true_0 guard_true_1. Qed.
Lemma equal_41569:Store.acc 41569%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 41569%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have A0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v0 41569%num 7966%num 7 ltac:(member)ltac:(typ).
 have A1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v1 41569%num 7966%num 7 ltac:(member)ltac:(typ).
 by rewrite A0 A1 equal_7966.
Qed.
Lemma equal_44953:Store.acc 44953%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44953%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_44911:TE.vtyp 44911%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have T0_41569:TE.vtyp 41569%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 7 by typ.
 have T0_45024:TE.vtyp 45024%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 7.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_7. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_7 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 44953%num((@Emux VarOrder.T (@Eref VarOrder.T (44911%num)) (@Eref VarOrder.T (41569%num)) (@Eref VarOrder.T (45024%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_44911 ?T0_41569 ?T0_45024 in E0.
 rewrite guard_true_0 in E0.
 have T1_44911:TE.vtyp 44911%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have T1_41569:TE.vtyp 41569%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 7 by typ.
 have T1_45024:TE.vtyp 45024%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 7.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_7. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_7 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 44953%num((@Emux VarOrder.T (@Eref VarOrder.T (44911%num)) (@Eref VarOrder.T (41569%num)) (@Eref VarOrder.T (45024%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_44911 ?T1_41569 ?T1_45024 in E1.
 rewrite guard_true_1 in E1.
 rewrite E0 E1.
 rewrite equal_41569.
 reflexivity.
Qed.
Lemma equal_44954:Store.acc 44954%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44954%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have A0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v0 44954%num 44953%num 7 ltac:(member)ltac:(typ).
 have A1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v1 44954%num 44953%num 7 ltac:(member)ltac:(typ).
 by rewrite A0 A1 equal_44953.
Qed.
Lemma equal_7956:Store.acc 7956%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 7956%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have A0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v0 7956%num 7574%num 64 ltac:(member)ltac:(typ).
 have A1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v1 7956%num 7574%num 64 ltac:(member)ltac:(typ).
 by rewrite A0 A1 equal_7574.
Qed.
Lemma equal_41415:Store.acc 41415%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 41415%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_7956:TE.vtyp 7956%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 64 by typ.
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 41415%num((@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (7956%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_7956 in E0.
 have T1_7956:TE.vtyp 7956%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 64 by typ.
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 41415%num((@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (7956%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_7956 in E1.
 rewrite E0 E1.
 rewrite equal_7956.
 reflexivity.
Qed.
Lemma equal_41571:Store.acc 41571%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 41571%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have A0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v0 41571%num 41415%num 64 ltac:(member)ltac:(typ).
 have A1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v1 41571%num 41415%num 64 ltac:(member)ltac:(typ).
 by rewrite A0 A1 equal_41415.
Qed.
Lemma equal_7954:Store.acc 7954%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 7954%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have A0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v0 7954%num 7570%num 64 ltac:(member)ltac:(typ).
 have A1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v1 7954%num 7570%num 64 ltac:(member)ltac:(typ).
 by rewrite A0 A1 equal_7570.
Qed.
Lemma equal_41570:Store.acc 41570%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 41570%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have A0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v0 41570%num 7954%num 64 ltac:(member)ltac:(typ).
 have A1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v1 41570%num 7954%num 64 ltac:(member)ltac:(typ).
 by rewrite A0 A1 equal_7954.
Qed.
Lemma equal_45150:Store.acc 45150%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45150%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_41571:TE.vtyp 41571%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 64 by typ.
 have T0_41570:TE.vtyp 41570%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 64 by typ.
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45150%num((@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (41571%num)) (@Eref VarOrder.T (41570%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_41571 ?T0_41570 in E0.
 have T1_41571:TE.vtyp 41571%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 64 by typ.
 have T1_41570:TE.vtyp 41570%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 64 by typ.
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45150%num((@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (41571%num)) (@Eref VarOrder.T (41570%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_41571 ?T1_41570 in E1.
 rewrite E0 E1.
 rewrite equal_41571 equal_41570.
 reflexivity.
Qed.
Lemma equal_45026:Store.acc 45026%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45026%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45150:TE.vtyp 45150%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 65.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_65. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_65 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45026%num((@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (45150%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45150 in E0.
 have T1_45150:TE.vtyp 45150%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 65.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_65. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_65 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45026%num((@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (45150%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45150 in E1.
 rewrite E0 E1.
 rewrite equal_45150.
 reflexivity.
Qed.
Lemma equal_44956:Store.acc 44956%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44956%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_44911:TE.vtyp 44911%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have T0_45026:TE.vtyp 45026%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 64.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_64. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_64 List.In];tauto. }
 have T0_45025:TE.vtyp 45025%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 64.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_64. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_64 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 44956%num((@Emux VarOrder.T (@Eref VarOrder.T (44911%num)) (@Eref VarOrder.T (45026%num)) (@Eref VarOrder.T (45025%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_44911 ?T0_45026 ?T0_45025 in E0.
 rewrite guard_true_0 in E0.
 have T1_44911:TE.vtyp 44911%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have T1_45026:TE.vtyp 45026%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 64.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_64. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_64 List.In];tauto. }
 have T1_45025:TE.vtyp 45025%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 64.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_64. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_64 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 44956%num((@Emux VarOrder.T (@Eref VarOrder.T (44911%num)) (@Eref VarOrder.T (45026%num)) (@Eref VarOrder.T (45025%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_44911 ?T1_45026 ?T1_45025 in E1.
 rewrite guard_true_1 in E1.
 rewrite E0 E1.
 rewrite equal_45026.
 reflexivity.
Qed.
Lemma equal_44957:Store.acc 44957%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44957%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have A0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v0 44957%num 44956%num 64 ltac:(member)ltac:(typ).
 have A1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v1 44957%num 44956%num 64 ltac:(member)ltac:(typ).
 by rewrite A0 A1 equal_44956.
Qed.
Lemma equal_45171:Store.acc 45171%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45171%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_41569:TE.vtyp 41569%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 7 by typ.
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45171%num((@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (41569%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_41569 in E0.
 have T1_41569:TE.vtyp 41569%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 7 by typ.
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45171%num((@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (41569%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_41569 in E1.
 rewrite E0 E1.
 rewrite equal_41569.
 reflexivity.
Qed.
Lemma equal_45145:Store.acc 45145%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45145%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_41573:TE.vtyp 41573%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1 by typ.
 have T0_45171:TE.vtyp 45171%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45145%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45171%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_41573 ?T0_45171 in E0.
 have T1_41573:TE.vtyp 41573%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1 by typ.
 have T1_45171:TE.vtyp 45171%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45145%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45171%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_41573 ?T1_45171 in E1.
 rewrite E0 E1.
 rewrite equal_41573 equal_45171.
 reflexivity.
Qed.
Lemma equal_45151:Store.acc 45151%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45151%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45145:TE.vtyp 45145%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45151%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45145%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45145 in E0.
 have T1_45145:TE.vtyp 45145%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45151%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45145%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45145 in E1.
 rewrite E0 E1.
 rewrite equal_45145.
 reflexivity.
Qed.
Lemma equal_45029:Store.acc 45029%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45029%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_41573:TE.vtyp 41573%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1 by typ.
 have T0_45151:TE.vtyp 45151%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45029%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45151%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_41573 ?T0_45151 in E0.
 have T1_41573:TE.vtyp 41573%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1 by typ.
 have T1_45151:TE.vtyp 45151%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45029%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45151%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_41573 ?T1_45151 in E1.
 rewrite E0 E1.
 rewrite equal_41573 equal_45151.
 reflexivity.
Qed.
Lemma equal_44958:Store.acc 44958%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44958%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_44911:TE.vtyp 44911%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have T0_45029:TE.vtyp 45029%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have T0_45028:TE.vtyp 45028%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 44958%num((@Emux VarOrder.T (@Eref VarOrder.T (44911%num)) (@Eref VarOrder.T (45029%num)) (@Eref VarOrder.T (45028%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_44911 ?T0_45029 ?T0_45028 in E0.
 rewrite guard_true_0 in E0.
 have T1_44911:TE.vtyp 44911%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have T1_45029:TE.vtyp 45029%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have T1_45028:TE.vtyp 45028%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 44958%num((@Emux VarOrder.T (@Eref VarOrder.T (44911%num)) (@Eref VarOrder.T (45029%num)) (@Eref VarOrder.T (45028%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_44911 ?T1_45029 ?T1_45028 in E1.
 rewrite guard_true_1 in E1.
 rewrite E0 E1.
 rewrite equal_45029.
 reflexivity.
Qed.
Lemma equal_44959:Store.acc 44959%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44959%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have A0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v0 44959%num 44958%num 1 ltac:(member)ltac:(typ).
 have A1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v1 44959%num 44958%num 1 ltac:(member)ltac:(typ).
 by rewrite A0 A1 equal_44958.
Qed.
Lemma equal_45169:Store.acc 45169%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45169%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_41569:TE.vtyp 41569%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 7 by typ.
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45169%num((@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (41569%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_41569 in E0.
 have T1_41569:TE.vtyp 41569%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 7 by typ.
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45169%num((@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (41569%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_41569 in E1.
 rewrite E0 E1.
 rewrite equal_41569.
 reflexivity.
Qed.
Lemma equal_45170:Store.acc 45170%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45170%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_41569:TE.vtyp 41569%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 7 by typ.
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45170%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41569%num)) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_41569 in E0.
 have T1_41569:TE.vtyp 41569%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 7 by typ.
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45170%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41569%num)) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_41569 in E1.
 rewrite E0 E1.
 rewrite equal_41569.
 reflexivity.
Qed.
Lemma equal_45168:Store.acc 45168%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45168%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45170:TE.vtyp 45170%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45168%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45170%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45170 in E0.
 have T1_45170:TE.vtyp 45170%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45168%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45170%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45170 in E1.
 rewrite E0 E1.
 rewrite equal_45170.
 reflexivity.
Qed.
Lemma equal_45166:Store.acc 45166%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45166%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45169:TE.vtyp 45169%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have T0_45168:TE.vtyp 45168%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45166%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45169%num)) (@Eref VarOrder.T (45168%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45169 ?T0_45168 in E0.
 have T1_45169:TE.vtyp 45169%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have T1_45168:TE.vtyp 45168%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45166%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45169%num)) (@Eref VarOrder.T (45168%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45169 ?T1_45168 in E1.
 rewrite E0 E1.
 rewrite equal_45169 equal_45168.
 reflexivity.
Qed.
Lemma equal_45167:Store.acc 45167%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45167%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_41569:TE.vtyp 41569%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 7 by typ.
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45167%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41569%num)) (@Econst VarOrder.T (Fuint 6) [:: true; false; false; false; false; true])))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_41569 in E0.
 have T1_41569:TE.vtyp 41569%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 7 by typ.
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45167%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41569%num)) (@Econst VarOrder.T (Fuint 6) [:: true; false; false; false; false; true])))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_41569 in E1.
 rewrite E0 E1.
 rewrite equal_41569.
 reflexivity.
Qed.
Lemma equal_45165:Store.acc 45165%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45165%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45167:TE.vtyp 45167%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45165%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45167%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45167 in E0.
 have T1_45167:TE.vtyp 45167%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45165%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45167%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45167 in E1.
 rewrite E0 E1.
 rewrite equal_45167.
 reflexivity.
Qed.
Lemma equal_45164:Store.acc 45164%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 45164%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_45166:TE.vtyp 45166%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have T0_45165:TE.vtyp 45165%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 45164%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45166%num)) (@Eref VarOrder.T (45165%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_45166 ?T0_45165 in E0.
 have T1_45166:TE.vtyp 45166%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have T1_45165:TE.vtyp 45165%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 45164%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45166%num)) (@Eref VarOrder.T (45165%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_45166 ?T1_45165 in E1.
 rewrite E0 E1.
 rewrite equal_45166 equal_45165.
 reflexivity.
Qed.
Lemma equal_44968:Store.acc 44968%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44968%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_41573:TE.vtyp 41573%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1 by typ.
 have T0_45164:TE.vtyp 45164%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 44968%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45164%num))))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_41573 ?T0_45164 in E0.
 have T1_41573:TE.vtyp 41573%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1 by typ.
 have T1_45164:TE.vtyp 45164%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 44968%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45164%num))))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_41573 ?T1_45164 in E1.
 rewrite E0 E1.
 rewrite equal_41573 equal_45164.
 reflexivity.
Qed.
Lemma equal_44940:Store.acc 44940%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44940%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have T0_44968:TE.vtyp 44968%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v0 44940%num((@Eref VarOrder.T (44968%num)))ltac:(member).
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices0 phase0 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)_ _ N0 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E0.
 cbn[LoFirrtl.type_of_fexpr]in E0.
 rewrite ?T0_44968 in E0.
 have T1_44968:TE.vtyp 44968%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)=Fuint 1.
 { apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_1. cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_1 List.In];tauto. }
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes v1 44940%num((@Eref VarOrder.T (44968%num)))ltac:(member).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices1 phase1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)_ _ N1 erefl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1.
 cbn[LoFirrtl.type_of_fexpr]in E1.
 rewrite ?T1_44968 in E1.
 rewrite E0 E1.
 rewrite equal_44968.
 reflexivity.
Qed.
Lemma equal_44941:Store.acc 44941%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44941%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 have A0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v0 44941%num 44940%num 1 ltac:(member)ltac:(typ).
 have A1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v1 44941%num 44940%num 1 ltac:(member)ltac:(typ).
 by rewrite A0 A1 equal_44940.
Qed.
Theorem same_payload_same_inner_inputs :Store.acc 44954%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44954%num(ActualRegisterLane.ActualRegisterLane.lane_store v1) /\
 Store.acc 44957%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44957%num(ActualRegisterLane.ActualRegisterLane.lane_store v1) /\
 Store.acc 44959%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44959%num(ActualRegisterLane.ActualRegisterLane.lane_store v1) /\
 Store.acc 44941%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44941%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof. exact(conj equal_44954(conj equal_44957(conj equal_44959 equal_44941))). Qed.
End Actual.
Print Assumptions same_payload_same_inner_inputs.
End DUTLSUIdleInputsStable.
