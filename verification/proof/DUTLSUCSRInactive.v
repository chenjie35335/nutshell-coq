From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ActualFlatEdgeView ActualRegisterLane DUTLSUSATPBindings DUTLSUSATPTypes BooleanNodeZero ParameterizedRFTransitionCone.
Module DUTLSUCSRInactive.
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
Let N41814:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41814%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7967%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]))(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 233(erefl true)).
Let N41813:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41813%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41814%num)) (@Eref VarOrder.T (8009%num)))(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 234(erefl true)).
Let N41788:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41788%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41813%num)) (@Eref VarOrder.T (41812%num)))(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 236(erefl true)).
Let N41542:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41542%num (@Eref VarOrder.T (41788%num))(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 237(erefl true)).
Theorem lsu_csr_inactive :Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->Store.acc 41543%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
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
 exact Zero41543.
Qed.
End Actual.
Print Assumptions lsu_csr_inactive.
End DUTLSUCSRInactive.
