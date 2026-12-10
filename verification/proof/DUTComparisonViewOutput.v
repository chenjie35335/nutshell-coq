From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion OriginalALUAssertion DUTAdd64Cone DUTAdd64Membership DUTAdd64Types DUTAdd64OutputTypes DUTAdd64Connections DUTAdd64OutputConnection DUTAdd64SelectionEvaluation DUTAdd64TypeSelectionBridge DUTAdd64SelectionTypes.
From NutProof Require DUTComparisonOutput DUTComparisonNodeEvaluation ActualFlatEdgeView ActualRegisterLane.
Module DUTComparisonViewOutput.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module A:=DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.
Local Opaque lo_module_0_stmts C.pending C.type_env TE.vtyp Store.acc.
Lemma wire_type {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) identifier typ:
 List.In(identifier,typ)(add64_runtime_wires++add64_output_wires) ->TE.vtyp identifier(V.view_types view)=typ.
Proof.
 move=>Member. apply List.in_app_iff in Member.
 have Initial:TE.vtyp identifier(C.type_env lo_module_0_ports lo_module_0_stmts)=typ.
 { destruct Member as[Member|Member].
   - have H:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ add64_runtime_initial_types Member.
     cbn[X0TypeEnvironment.X0TypeEnvironment.wire_initial_check]in H. by move/eqP:H.
   - have H:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ add64_output_initial_types Member.
     cbn[X0TypeEnvironment.X0TypeEnvironment.wire_initial_check]in H. by move/eqP:H. }
 have Outside:all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside identifier)(C.pending lo_module_0_stmts).
 { destruct Member as[Member|Member].
   - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ add64_runtime_outside_pending Member).
   - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ add64_output_outside_pending Member). }
 have Frame:TE.find identifier(V.view_types view)=TE.find identifier(C.type_env lo_module_0_ports lo_module_0_stmts).
 { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame;[exact(V.view_settle view)|exact Outside]. }
 by rewrite(type_find_congruence _ _ _ Frame)Initial.
Qed.
Lemma selection_equations {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 add64_selection_equations choices phase(V.view_types view)(L.lane_store view).
Proof.
 apply List.Forall_forall. move=>st Member.
 have[sink[body Same]]:=add64_selection_node st Member. subst st.
 apply(V.view_nodes view). apply snode_is_pending. exact(add64_selection_member _ Member).
Qed.
Lemma driver_equations {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 dut_add64_driver_equations choices phase[::](V.view_types view)(L.lane_store view).
Proof.
 apply List.Forall_forall. move=>st Member.
 have Equations:=selection_equations view.
 apply(proj1(List.Forall_forall _ _)Equations).
 cbn[dut_add64_cone_stmts List.In]in Member.
 repeat destruct Member as[Same|Member];try contradiction;subst st;
 unfold add64_selection_statements;repeat(first[left;reflexivity|right]).
Qed.
Lemma required_types {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):A.add64_required_types(V.view_types view).
Proof.
 eapply A.add64_selection_types.
 - eapply A.add64_frontier_from_settle. exact(V.view_settle view).
 - apply add64_selection_has_type_equations. exact(selection_equations view).
Qed.
Lemma comparison_types {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 TE.vtyp 45803%num(V.view_types view)=Fuint 1 /\TE.vtyp 45801%num(V.view_types view)=Fuint 1.
Proof.
 have Equations:=selection_equations view.
 have Each st:List.In st add64_selection_statements ->dut_add64_node_equation choices phase[::](V.view_types view)(L.lane_store view)st.
 { exact(proj1(List.Forall_forall _ _)Equations st). }
 have E9:=Each lo_module_0_stmt_17009 ltac:(unfold add64_selection_statements;repeat(first[left;reflexivity|right])).
 have E10:=Each lo_module_0_stmt_17010 ltac:(unfold add64_selection_statements;repeat(first[left;reflexivity|right])).
 have E11:=Each lo_module_0_stmt_17011 ltac:(unfold add64_selection_statements;repeat(first[left;reflexivity|right])).
 have[T9 _]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E9 Logic.eq_refl.
 have[T10 _]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E10 Logic.eq_refl.
 have[T11 _]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E11 Logic.eq_refl.
 change(TE.vtyp 45801%num(V.view_types view)=Fuint 1)in T9.
 change(TE.vtyp 45860%num(V.view_types view)=Fuint 1)in T10.
 cbn[LoFirrtl.type_of_fexpr]in T11. rewrite T9 T10 in T11.
 split;assumption.
Qed.
Theorem actual_output {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) opcode:
 List.In opcode[::2;3] ->Store.acc 41617%num(L.lane_store view)=from_nat 7 opcode ->
 Store.acc 41695%num(L.lane_store view)=zext 63[::if Nat.eqb opcode 2
 then(to_Z(Store.acc 41619%num(L.lane_store view)) <?to_Z(Store.acc 41618%num(L.lane_store view)))%Z
 else(to_Zpos(Store.acc 41619%num(L.lane_store view)) <?to_Zpos(Store.acc 41618%num(L.lane_store view)))%Z].
Proof.
 move=>Class Function.
 have FuncType:=wire_type view 41617%num(Fuint 7)ltac:(cbn[add64_runtime_wires add64_output_wires List.In cat];tauto).
 have LeftType:=wire_type view 41619%num(Fuint 64)ltac:(cbn[add64_runtime_wires add64_output_wires List.In cat];tauto).
 have RightType:=wire_type view 41618%num(Fuint 64)ltac:(cbn[add64_runtime_wires add64_output_wires List.In cat];tauto).
 have OutputType:=wire_type view 41695%num(Fuint 64)ltac:(cbn[add64_runtime_wires add64_output_wires List.In cat];tauto).
 have LeftConnection:=V.view_connections view 41619%num(@Eref VarOrder.T 41415%num)
 ltac:(apply add64_connection_pending;cbn[add64_connections List.In];tauto).
 have RightConnection:=V.view_connections view 41618%num(@Eref VarOrder.T 41413%num)
 ltac:(apply add64_connection_pending;cbn[add64_connections List.In];tauto).
 have OutputConnection:=V.view_connections view 41695%num(@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T 45568%num))
 ltac:(apply add64_output_connection_pending;by left).
 have LeftSize:=add64_connection_width _ _ _ _ _ _ _ _ LeftConnection LeftType.
 have RightSize:=add64_connection_width _ _ _ _ _ _ _ _ RightConnection RightType.
 have[SignedType UnsignedType]:=comparison_types view.
 exact(DUTComparisonOutput.DUTComparisonOutput.actual_output choices phase[::](V.view_types view)(L.lane_store view)opcode _ _
 Class(driver_equations view)
 (DUTComparisonNodeEvaluation.DUTComparisonNodeEvaluation.core_equations view)
 (DUTComparisonNodeEvaluation.DUTComparisonNodeEvaluation.selection_equations view)
 FuncType LeftType RightType(required_types view)SignedType UnsignedType Function
 Logic.eq_refl Logic.eq_refl LeftSize RightSize OutputConnection OutputType).
Qed.
Print Assumptions actual_output.
End DUTComparisonViewOutput.
