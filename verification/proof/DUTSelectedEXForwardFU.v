From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic FastLoSegments NutCoreSegmentCertificates OriginalX0Assertion DUTAdd64Membership X0ConnectionEquations ActualRegisterLane ActualFlatEdgeView NonForwardableFUView.
From NutProof Require Import LoExpressionFacts.
Module DUTSelectedEXForwardFU.
Import ActualFlatEdgeView.ActualFlatEdgeView.
Ltac member:=apply NonForwardableFUBindings.NonForwardableFUBindings.member_pending;cbn[NonForwardableFUBindings.NonForwardableFUBindings.statements List.In];tauto.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem excluded_comparisons_selectors_false {choices phase previous inputs states}
 (view : edge_view choices phase previous inputs states) fu :
 (forall bit,LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.ebinop_op(Bcomp Bneq)(Fuint 3)(Fuint 1)(from_nat 3 fu)[::bit])=[::true]) ->
 Store.acc (7967%num) (LoCircuit.LoCircuit.current_values (view_state view)) = from_nat 3 fu ->
 Store.acc (46007%num) (LoCircuit.LoCircuit.current_values (view_state view)) = [::false] /\
 Store.acc (46006%num) (LoCircuit.LoCircuit.current_values (view_state view)) = [::false].
Proof.
 move=> Compare FU.
 have FU8015 := NonForwardableFUView.NonForwardableFUView.ex_fu_alias view. rewrite FU NonForwardableFUSemantics.NonForwardableFUSemantics.fit_fu_code in FU8015.
 have T8015 : TE.vtyp (8015%num) (view_types view) = Fuint 3.
 { apply (NonForwardableFUView.NonForwardableFUView.wire_type view). cbn [NonForwardableFUBindings.NonForwardableFUBindings.wires List.In]; tauto. }
 have T8021 : TE.vtyp (8021%num) (view_types view) = Fuint 1.
 { apply (NonForwardableFUView.NonForwardableFUView.wire_type view). cbn [NonForwardableFUBindings.NonForwardableFUBindings.wires List.In]; tauto. }
 have T8023 : TE.vtyp (8023%num) (view_types view) = Fuint 1.
 { apply (NonForwardableFUView.NonForwardableFUView.wire_type view). cbn [NonForwardableFUBindings.NonForwardableFUBindings.wires List.In]; tauto. }
 have T46046 := proj1 (view_nodes view (46046%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8021%num)) (@Eref VarOrder.T (8023%num))) ltac:(member)).
 cbn [LoFirrtl.type_of_fexpr] in T46046. rewrite T8021 T8023 in T46046.
 change (TE.vtyp (46046%num) (view_types view) = Fuint 1) in T46046.
 have T46221 := proj1 (view_nodes view (46221%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (8099%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)).
 change (TE.vtyp (46221%num) (view_types view) = Fuint 1) in T46221.
 have T46220 := proj1 (view_nodes view (46220%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (8099%num)) (@Eref VarOrder.T (8019%num))) ltac:(member)).
 change (TE.vtyp (46220%num) (view_types view) = Fuint 1) in T46220.
 have T46219 := proj1 (view_nodes view (46219%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46221%num)) (@Eref VarOrder.T (46220%num))) ltac:(member)).
 cbn [LoFirrtl.type_of_fexpr] in T46219. rewrite T46221 T46220 in T46219.
 change (TE.vtyp (46219%num) (view_types view) = Fuint 1) in T46219.
 have T46207 := proj1 (view_nodes view (46207%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46219%num)) (@Eref VarOrder.T (46046%num))) ltac:(member)).
 cbn [LoFirrtl.type_of_fexpr] in T46207. rewrite T46219 T46046 in T46207.
 change (TE.vtyp (46207%num) (view_types view) = Fuint 1) in T46207.
 have T46218 := proj1 (view_nodes view (46218%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (8098%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)).
 change (TE.vtyp (46218%num) (view_types view) = Fuint 1) in T46218.
 have T46217 := proj1 (view_nodes view (46217%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (8098%num)) (@Eref VarOrder.T (8019%num))) ltac:(member)).
 change (TE.vtyp (46217%num) (view_types view) = Fuint 1) in T46217.
 have T46216 := proj1 (view_nodes view (46216%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46218%num)) (@Eref VarOrder.T (46217%num))) ltac:(member)).
 cbn [LoFirrtl.type_of_fexpr] in T46216. rewrite T46218 T46217 in T46216.
 change (TE.vtyp (46216%num) (view_types view) = Fuint 1) in T46216.
 have T46203 := proj1 (view_nodes view (46203%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46216%num)) (@Eref VarOrder.T (46046%num))) ltac:(member)).
 cbn [LoFirrtl.type_of_fexpr] in T46203. rewrite T46216 T46046 in T46203.
 change (TE.vtyp (46203%num) (view_types view) = Fuint 1) in T46203.
 have Equation46223 := view_nodes view (46223%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (8015%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member).
 have [T46223 E46223] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (view_types view)
 (LoCircuit.LoCircuit.current_values (view_state view)) (46223%num) _ Equation46223 Logic.eq_refl.
 change (TE.vtyp (46223%num) (view_types view) = Fuint 1) in T46223.
 rewrite value_binary in E46223. cbn [LoFirrtl.type_of_fexpr] in E46223.
 rewrite T8015 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E46223.
 rewrite FU8015 in E46223.
 change (Store.acc (46223%num) (LoCircuit.LoCircuit.current_values (view_state view)) =
 LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Bneq) (Fuint 3) (Fuint 1)
 (from_nat 3 fu) [::false])) in E46223.
 rewrite (Compare false) in E46223.
 have Equation46222 := view_nodes view (46222%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (8015%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) ltac:(member).
 have [T46222 E46222] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (view_types view)
 (LoCircuit.LoCircuit.current_values (view_state view)) (46222%num) _ Equation46222 Logic.eq_refl.
 change (TE.vtyp (46222%num) (view_types view) = Fuint 1) in T46222.
 rewrite value_binary in E46222. cbn [LoFirrtl.type_of_fexpr] in E46222.
 rewrite T8015 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E46222.
 rewrite FU8015 in E46222.
 change (Store.acc (46222%num) (LoCircuit.LoCircuit.current_values (view_state view)) =
 LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Bneq) (Fuint 3) (Fuint 1)
 (from_nat 3 fu) [::true])) in E46222.
 rewrite (Compare true) in E46222.
 have Equation46202 := view_nodes view (46202%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46223%num)) (@Eref VarOrder.T (46222%num))) ltac:(member).
 have [T46202 E46202] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (view_types view)
 (LoCircuit.LoCircuit.current_values (view_state view)) (46202%num) _ Equation46202 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T46202. rewrite T46223 T46222 in T46202.
 change (TE.vtyp (46202%num) (view_types view) = Fuint 1) in T46202.
 rewrite value_binary in E46202. cbn [LoFirrtl.type_of_fexpr] in E46202.
 rewrite T46223 T46222 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E46202.
 rewrite E46223 E46222 in E46202.
 change (Store.acc (46202%num) (LoCircuit.LoCircuit.current_values (view_state view)) = [::true]) in E46202.
 have Equation46209 := view_nodes view (46209%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (46202%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member).
 have [T46209 E46209] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (view_types view)
 (LoCircuit.LoCircuit.current_values (view_state view)) (46209%num) _ Equation46209 Logic.eq_refl.
 change (TE.vtyp (46209%num) (view_types view) = Fuint 1) in T46209.
 rewrite value_binary in E46209. cbn [LoFirrtl.type_of_fexpr] in E46209.
 rewrite T46202 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E46209.
 rewrite E46202 in E46209.
 change (Store.acc (46209%num) (LoCircuit.LoCircuit.current_values (view_state view)) = [::false]) in E46209.
 have Equation46208 := view_nodes view (46208%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (46202%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member).
 have [T46208 E46208] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (view_types view)
 (LoCircuit.LoCircuit.current_values (view_state view)) (46208%num) _ Equation46208 Logic.eq_refl.
 change (TE.vtyp (46208%num) (view_types view) = Fuint 1) in T46208.
 rewrite value_binary in E46208. cbn [LoFirrtl.type_of_fexpr] in E46208.
 rewrite T46202 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E46208.
 rewrite E46202 in E46208.
 change (Store.acc (46208%num) (LoCircuit.LoCircuit.current_values (view_state view)) = [::false]) in E46208.
 have Equation46007 := view_nodes view (46007%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46207%num)) (@Eref VarOrder.T (46209%num))) ltac:(member).
 have [T46007 E46007] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (view_types view)
 (LoCircuit.LoCircuit.current_values (view_state view)) (46007%num) _ Equation46007 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T46007. rewrite T46207 T46209 in T46007.
 change (TE.vtyp (46007%num) (view_types view) = Fuint 1) in T46007.
 rewrite value_binary in E46007. cbn [LoFirrtl.type_of_fexpr] in E46007.
 rewrite T46207 T46209 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E46007.
 rewrite E46209 in E46007.
 change (Store.acc (46007%num) (LoCircuit.LoCircuit.current_values (view_state view)) =
 LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1)
 (Store.acc (46207%num) (LoCircuit.LoCircuit.current_values (view_state view))) [::false])) in E46007.
 rewrite NonForwardableFUSemantics.NonForwardableFUSemantics.fit_and_false_any_word in E46007.
 have Equation46006 := view_nodes view (46006%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46203%num)) (@Eref VarOrder.T (46208%num))) ltac:(member).
 have [T46006 E46006] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (view_types view)
 (LoCircuit.LoCircuit.current_values (view_state view)) (46006%num) _ Equation46006 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T46006. rewrite T46203 T46208 in T46006.
 change (TE.vtyp (46006%num) (view_types view) = Fuint 1) in T46006.
 rewrite value_binary in E46006. cbn [LoFirrtl.type_of_fexpr] in E46006.
 rewrite T46203 T46208 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E46006.
 rewrite E46208 in E46006.
 change (Store.acc (46006%num) (LoCircuit.LoCircuit.current_values (view_state view)) =
 LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1)
 (Store.acc (46203%num) (LoCircuit.LoCircuit.current_values (view_state view))) [::false])) in E46006.
 rewrite NonForwardableFUSemantics.NonForwardableFUSemantics.fit_and_false_any_word in E46006.
 split; assumption.
Qed.

Definition fu_statements:seq(fstmt VarOrder.T):=[::lo_module_0_stmt_56516].
Definition fu_positions:seq nat:=[::56516].
Lemma fu_slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)fu_positions=fu_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_bounds:all(fun n=>n<size lo_module_0_stmts)fu_positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_filter:all x0_pending_filter fu_statements=true.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_pending:List.In lo_module_0_stmt_56516(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - apply(selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts fu_positions).
   + intros n InN. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ fu_bounds InN).
   + rewrite fu_slice. left;reflexivity.
 - reflexivity.
Qed.
Lemma fu_initial_type:TE.vtyp(7967%num)(LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 3.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_type_frame:all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside(7967%num))lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_fu_size {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states):
 size(Store.acc(7967%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3.
Proof.
 have Typ:TE.vtyp(7967%num)(view_types view)=Fuint 3.
 { apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
   - rewrite type_env_filter nut_segment_declarations_correct. exact fu_initial_type.
   - exact fu_type_frame. }
 have Eq:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view(7967%num)(7596%num)3 fu_pending Typ.
 rewrite Eq ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact(size_low 3 _).
Qed.
Lemma excluded_compare fu bit : List.In fu [::2;3;4;5;6;7] ->
 LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.ebinop_op(Bcomp Bneq)(Fuint 3)(Fuint 1)(from_nat 3 fu)[::bit])=[::true].
Proof. intros [Same|[Same|[Same|[Same|[Same|[Same|Bad]]]]]];try contradiction;subst fu;destruct bit;reflexivity. Qed.
Definition ex_flag (right:bool):VarOrder.T:=if right then 46006%num else 46007%num.
Theorem selected_ex_fu {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) right :
 Store.acc(ex_flag right)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc(7967%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 \/
 Store.acc(7967%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1.
Proof.
 intro Selected.
 have Reject fu (Outside:List.In fu [::2;3;4;5;6;7]):
 Store.acc(7967%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 fu ->False.
 { intro FU. have [Left Right]:=excluded_comparisons_selectors_false view fu (fun bit=>excluded_compare fu bit Outside) FU.
   destruct right;cbn[ex_flag]in Selected;[rewrite Right in Selected|rewrite Left in Selected];discriminate Selected. }
 have Width:=actual_fu_size view.
 remember(Store.acc(7967%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))as word eqn:Word.
 destruct word as[|a[|b[|c[|d rest]]]];cbn[size]in Width;try discriminate Width.
 destruct a,b,c;try(left;reflexivity);try(right;reflexivity);
 exfalso;first [apply(Reject 2);[cbn[List.In];tauto|reflexivity]|apply(Reject 3);[cbn[List.In];tauto|reflexivity]|apply(Reject 4);[cbn[List.In];tauto|reflexivity]|apply(Reject 5);[cbn[List.In];tauto|reflexivity]|apply(Reject 6);[cbn[List.In];tauto|reflexivity]|apply(Reject 7);[cbn[List.In];tauto|reflexivity]].
Qed.
Print Assumptions selected_ex_fu.

End DUTSelectedEXForwardFU.
