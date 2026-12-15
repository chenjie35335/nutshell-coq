From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone LoExpressionFacts NonForwardableFUBindings NonForwardableFUSemantics.
Module NonForwardableFUView.





(* Import names; do not create a large alias of ActualFlatEdgeView. *)
Import ActualFlatEdgeView.ActualFlatEdgeView.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply NutProof.NonForwardableFUBindings.NonForwardableFUBindings.member_pending; cbn [NutProof.NonForwardableFUBindings.NonForwardableFUBindings.statements List.In]; tauto.
Lemma wire_type {choices phase previous inputs states}
 (view : edge_view choices phase previous inputs states) id typ :
 List.In (id,typ) NutProof.NonForwardableFUBindings.NonForwardableFUBindings.wires -> TE.vtyp id (view_types view) = typ.
Proof.
 move=> Member. apply ActualRegisterLane.ActualRegisterLane.lane_type_from_frame.
 - apply/eqP. exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.NonForwardableFUBindings.NonForwardableFUBindings.initial_types Member).
 - exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.NonForwardableFUBindings.NonForwardableFUBindings.outside_full Member).
Qed.
Lemma ex_fu_alias {choices phase previous inputs states}
 (view : edge_view choices phase previous inputs states) :
 Store.acc (8015%num) (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 3) (Store.acc (7967%num) (firrtl.LoCircuit.LoCircuit.current_values (view_state view))).
Proof.
 have T8014 : TE.vtyp (8014%num) (view_types view) = Fuint 3.
 { apply (wire_type view). cbn [NutProof.NonForwardableFUBindings.NonForwardableFUBindings.wires List.In]; tauto. }
 have T8015 : TE.vtyp (8015%num) (view_types view) = Fuint 3.
 { apply (wire_type view). cbn [NutProof.NonForwardableFUBindings.NonForwardableFUBindings.wires List.In]; tauto. }
 have Alias8014 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view
 (8014%num) (7967%num) 3 ltac:(member) T8014.
 have Alias8015 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view
 (8015%num) (8014%num) 3 ltac:(member) T8015.
 rewrite Alias8014 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Alias8015. exact Alias8015.
Qed.
Theorem nonforwardable_fu_code_selectors_false {choices phase previous inputs states}
 (view : edge_view choices phase previous inputs states) fu :
 NutProof.NonForwardableFUSemantics.NonForwardableFUSemantics.nonforwardable_code fu ->
 Store.acc (7967%num) (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) = from_nat 3 fu ->
 Store.acc (46007%num) (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) = [::false] /\
 Store.acc (46006%num) (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) = [::false].
Proof.
 move=> Code FU.
 have FU8015 := ex_fu_alias view. rewrite FU NutProof.NonForwardableFUSemantics.NonForwardableFUSemantics.fit_fu_code in FU8015.
 have T8015 : TE.vtyp (8015%num) (view_types view) = Fuint 3.
 { apply (wire_type view). cbn [NutProof.NonForwardableFUBindings.NonForwardableFUBindings.wires List.In]; tauto. }
 have T8021 : TE.vtyp (8021%num) (view_types view) = Fuint 1.
 { apply (wire_type view). cbn [NutProof.NonForwardableFUBindings.NonForwardableFUBindings.wires List.In]; tauto. }
 have T8023 : TE.vtyp (8023%num) (view_types view) = Fuint 1.
 { apply (wire_type view). cbn [NutProof.NonForwardableFUBindings.NonForwardableFUBindings.wires List.In]; tauto. }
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
 have [T46223 E46223] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) (46223%num) _ Equation46223 Logic.eq_refl.
 change (TE.vtyp (46223%num) (view_types view) = Fuint 1) in T46223.
 rewrite value_binary in E46223. cbn [LoFirrtl.type_of_fexpr] in E46223.
 rewrite T8015 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E46223.
 rewrite FU8015 in E46223.
 change (Store.acc (46223%num) (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Bneq) (Fuint 3) (Fuint 1)
 (from_nat 3 fu) [::false])) in E46223.
 rewrite (NutProof.NonForwardableFUSemantics.NonForwardableFUSemantics.nonforwardable_neq_forwardable fu false Code) in E46223.
 have Equation46222 := view_nodes view (46222%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (8015%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) ltac:(member).
 have [T46222 E46222] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) (46222%num) _ Equation46222 Logic.eq_refl.
 change (TE.vtyp (46222%num) (view_types view) = Fuint 1) in T46222.
 rewrite value_binary in E46222. cbn [LoFirrtl.type_of_fexpr] in E46222.
 rewrite T8015 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E46222.
 rewrite FU8015 in E46222.
 change (Store.acc (46222%num) (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Bneq) (Fuint 3) (Fuint 1)
 (from_nat 3 fu) [::true])) in E46222.
 rewrite (NutProof.NonForwardableFUSemantics.NonForwardableFUSemantics.nonforwardable_neq_forwardable fu true Code) in E46222.
 have Equation46202 := view_nodes view (46202%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46223%num)) (@Eref VarOrder.T (46222%num))) ltac:(member).
 have [T46202 E46202] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) (46202%num) _ Equation46202 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T46202. rewrite T46223 T46222 in T46202.
 change (TE.vtyp (46202%num) (view_types view) = Fuint 1) in T46202.
 rewrite value_binary in E46202. cbn [LoFirrtl.type_of_fexpr] in E46202.
 rewrite T46223 T46222 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E46202.
 rewrite E46223 E46222 in E46202.
 change (Store.acc (46202%num) (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) = [::true]) in E46202.
 have Equation46209 := view_nodes view (46209%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (46202%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member).
 have [T46209 E46209] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) (46209%num) _ Equation46209 Logic.eq_refl.
 change (TE.vtyp (46209%num) (view_types view) = Fuint 1) in T46209.
 rewrite value_binary in E46209. cbn [LoFirrtl.type_of_fexpr] in E46209.
 rewrite T46202 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E46209.
 rewrite E46202 in E46209.
 change (Store.acc (46209%num) (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) = [::false]) in E46209.
 have Equation46208 := view_nodes view (46208%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (46202%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member).
 have [T46208 E46208] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) (46208%num) _ Equation46208 Logic.eq_refl.
 change (TE.vtyp (46208%num) (view_types view) = Fuint 1) in T46208.
 rewrite value_binary in E46208. cbn [LoFirrtl.type_of_fexpr] in E46208.
 rewrite T46202 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E46208.
 rewrite E46202 in E46208.
 change (Store.acc (46208%num) (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) = [::false]) in E46208.
 have Equation46007 := view_nodes view (46007%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46207%num)) (@Eref VarOrder.T (46209%num))) ltac:(member).
 have [T46007 E46007] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) (46007%num) _ Equation46007 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T46007. rewrite T46207 T46209 in T46007.
 change (TE.vtyp (46007%num) (view_types view) = Fuint 1) in T46007.
 rewrite value_binary in E46007. cbn [LoFirrtl.type_of_fexpr] in E46007.
 rewrite T46207 T46209 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E46007.
 rewrite E46209 in E46007.
 change (Store.acc (46007%num) (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1)
 (Store.acc (46207%num) (firrtl.LoCircuit.LoCircuit.current_values (view_state view))) [::false])) in E46007.
 rewrite NutProof.NonForwardableFUSemantics.NonForwardableFUSemantics.fit_and_false_any_word in E46007.
 have Equation46006 := view_nodes view (46006%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46203%num)) (@Eref VarOrder.T (46208%num))) ltac:(member).
 have [T46006 E46006] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) (46006%num) _ Equation46006 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T46006. rewrite T46203 T46208 in T46006.
 change (TE.vtyp (46006%num) (view_types view) = Fuint 1) in T46006.
 rewrite value_binary in E46006. cbn [LoFirrtl.type_of_fexpr] in E46006.
 rewrite T46203 T46208 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E46006.
 rewrite E46208 in E46006.
 change (Store.acc (46006%num) (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1)
 (Store.acc (46203%num) (firrtl.LoCircuit.LoCircuit.current_values (view_state view))) [::false])) in E46006.
 rewrite NutProof.NonForwardableFUSemantics.NonForwardableFUSemantics.fit_and_false_any_word in E46006.
 split; assumption.
Qed.
(* Exact requested interface: an actual edge view and FU7967 in {2,3,4}.
   No dependency, write-enable, busy, valid, flush or reset value premise. *)
Theorem nonforwardable_fu_ex_selectors_false {choices phase previous inputs states}
 (view : edge_view choices phase previous inputs states) :
 (Store.acc (7967%num) (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) = from_nat 3 2 \/
  Store.acc (7967%num) (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) = from_nat 3 3 \/
  Store.acc (7967%num) (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) = from_nat 3 4) ->
 Store.acc (46007%num) (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) = [::false] /\
 Store.acc (46006%num) (firrtl.LoCircuit.LoCircuit.current_values (view_state view)) = [::false].
Proof.
 move=> [FU|[FU|FU]].
 - exact (nonforwardable_fu_code_selectors_false view 2 (or_introl Logic.eq_refl) FU).
 - exact (nonforwardable_fu_code_selectors_false view 3 (or_intror (or_introl Logic.eq_refl)) FU).
 - exact (nonforwardable_fu_code_selectors_false view 4 (or_intror (or_intror Logic.eq_refl)) FU).
Qed.
Print Assumptions ex_fu_alias.
Print Assumptions nonforwardable_fu_ex_selectors_false.
End NonForwardableFUView.
