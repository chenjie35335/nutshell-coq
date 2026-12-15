From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ALUPredictionTypes ActualFlatEdgeView ActualRegisterLane ActualSelectedNodeEquations DUTAdd64Connections DUTAdd64OutputTypes DUTAdd64Types DUTBranchComparisonCore DUTBranchResolvedTarget DUTComparisonViewOutput DUTMisalignmentException LoExpressionFacts ParameterizedRFTransitionCone ReferenceImmediateMuxSemantics TypeFlowCertificates.




Import DUTAdd64Types DUTAdd64OutputTypes DUTAdd64Connections TypeFlowCertificates LoExpressionFacts.
Module DUTBranchTakenArithmetic.







Definition fields:seq(VarOrder.T*fgtyp):=[::(45810%num,Fuint 64);(45809%num,Fuint 1);(45805%num,Fuint 1);(45803%num,Fuint 1);(45801%num,Fuint 1);(45807%num,Fuint 2);(45806%num,Fuint 1);(45804%num,Fuint 1);(45802%num,Fuint 1);(45800%num,Fuint 1);(45799%num,Fuint 1);(45797%num,Fuint 1);(45798%num,Fuint 1);(45796%num,Fuint 1);(45795%num,Fuint 1);(45794%num,Fuint 1);(45573%num,Fuint 1)].
Lemma checked:all(fun item=>check_type_targets[::item.1]item.2(propagate_node_types NutProof.ALUPredictionTypes.ALUPredictionTypes.nodes(frontier_type_table NutProof.ALUPredictionTypes.ALUPredictionTypes.frontier)))fields=true.
Proof. vm_compute;reflexivity. Qed.
Definition predicate n left right:=nth false[::left==right;~~(left==right);(to_Z left <?to_Z right)%Z;~~(to_Z left <?to_Z right)%Z;(to_Zpos left <?to_Zpos right)%Z;~~(to_Zpos left <?to_Zpos right)%Z]n.
Lemma xor_zero_eq left right:size left=size right ->is_zero(xorB left right)=(left==right).
Proof.
 elim:left right=>[|bit left IH][|other right]Width;try discriminate Width;first reflexivity.
 have Tail:size left=size right by injection Width.
 rewrite xorB_cons is_zero_cons(IH right Tail). destruct bit,other;reflexivity.
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma field id typ:List.In(id,typ)fields ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. apply(checked_type_targets_sound NutProof.ALUPredictionTypes.ALUPredictionTypes.frontier NutProof.ALUPredictionTypes.ALUPredictionTypes.nodes[::id]typ(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - apply List.Forall_forall. move=>[key kind]InFront. exact(NutProof.ALUPredictionTypes.ALUPredictionTypes.frontier_type view key kind InFront).
 - apply(formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   exact(ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.ALUPredictionTypes.ALUPredictionTypes.nodes NutProof.ALUPredictionTypes.ALUPredictionTypes.node_tags NutProof.ALUPredictionTypes.ALUPredictionTypes.node_pending).
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ checked Member).
 - left;reflexivity.
Qed.
Theorem actual_taken n:n<6 ->
 Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code n) ->
 Store.acc 45573%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::predicate n(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 move=>Bound Function.
 have[Unsigned Signed]:=DUTBranchComparisonCore.DUTBranchComparisonCore.actual_core view n Bound Function.
 have LeftType:=NutProof.DUTComparisonViewOutput.DUTComparisonViewOutput.wire_type view 41619%num(Fuint 64)ltac:(cbn[add64_runtime_wires add64_output_wires List.In cat];tauto).
 have LeftConnection:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41619%num(@Eref VarOrder.T 41415%num)ltac:(apply add64_connection_pending;cbn[add64_connections List.In];tauto).
 have LeftWidth:=add64_connection_width _ _ _ _ _ _ _ _ LeftConnection LeftType.
 have RightType:=NutProof.DUTComparisonViewOutput.DUTComparisonViewOutput.wire_type view 41618%num(Fuint 64)ltac:(cbn[add64_runtime_wires add64_output_wires List.In cat];tauto).
 have RightConnection:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41618%num(@Eref VarOrder.T 41413%num)ltac:(apply add64_connection_pending;cbn[add64_connections List.In];tauto).
 have RightWidth:=add64_connection_width _ _ _ _ _ _ _ _ RightConnection RightType.
 have[T45810 V45810]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(132,111)45810%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in V45810.
 cbn[LoFirrtl.type_of_fexpr]in V45810.
 rewrite RightType in V45810.
 rewrite LeftType in V45810.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V45810.
 have[T45809 V45809]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,38)45809%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in V45809.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V45809.
 have[T45805 V45805]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,39)45805%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in V45805.
 cbn[LoFirrtl.type_of_fexpr]in V45805.
 rewrite(field 45809%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in V45805.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V45805.
 have[T45807 V45807]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,43)45807%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in V45807.
 rewrite ?(NutProof.ALUPredictionTypes.ALUPredictionTypes.frontier_type view 41617%num(Fuint 7)ltac:(cbn[NutProof.ALUPredictionTypes.ALUPredictionTypes.frontier List.In];tauto))in V45807.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V45807.
 have[T45806 V45806]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,44)45806%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in V45806.
 cbn[LoFirrtl.type_of_fexpr]in V45806.
 rewrite(field 45807%num(Fuint 2)ltac:(cbn[fields List.In];tauto))in V45806.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V45806.
 have[T45804 V45804]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,45)45804%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in V45804.
 cbn[LoFirrtl.type_of_fexpr]in V45804.
 rewrite(field 45807%num(Fuint 2)ltac:(cbn[fields List.In];tauto))in V45804.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V45804.
 have[T45802 V45802]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,46)45802%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in V45802.
 cbn[LoFirrtl.type_of_fexpr]in V45802.
 rewrite(field 45807%num(Fuint 2)ltac:(cbn[fields List.In];tauto))in V45802.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V45802.
 have[T45800 V45800]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,47)45800%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V45800.
 cbn[LoFirrtl.type_of_fexpr]in V45800.
 rewrite(field 45805%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in V45800.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V45800.
 have[T45799 V45799]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,48)45799%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V45799.
 cbn[LoFirrtl.type_of_fexpr]in V45799.
 rewrite(field 45803%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in V45799.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V45799.
 have[T45797 V45797]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,49)45797%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V45797.
 cbn[LoFirrtl.type_of_fexpr]in V45797.
 rewrite(field 45801%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in V45797.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V45797.
 have[T45798 V45798]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,50)45798%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in V45798.
 cbn[LoFirrtl.type_of_fexpr]in V45798.
 rewrite(field 45799%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in V45798.
 rewrite(field 45800%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in V45798.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V45798.
 have[T45796 V45796]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,51)45796%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in V45796.
 cbn[LoFirrtl.type_of_fexpr]in V45796.
 rewrite(field 45797%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in V45796.
 rewrite(field 45798%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in V45796.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V45796.
 have[T45795 V45795]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,53)45795%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in V45795.
 rewrite(field 45796%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in V45795.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V45795.
 have[T45794 V45794]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,52)45794%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in V45794.
 rewrite ?(NutProof.ALUPredictionTypes.ALUPredictionTypes.frontier_type view 41617%num(Fuint 7)ltac:(cbn[NutProof.ALUPredictionTypes.ALUPredictionTypes.frontier List.In];tauto))in V45794.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V45794.
 have[T45573 V45573]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,54)45573%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in V45573.
 cbn[LoFirrtl.type_of_fexpr]in V45573.
 rewrite(field 45794%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in V45573.
 rewrite(field 45795%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in V45573.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V45573.
 have XorWidth:size(xorB(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))= 64 by rewrite size_xorB LeftWidth RightWidth maxnn.
 change(Store.acc 45810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(xorB(zext 0(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(zext 0(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))))in V45810.
 rewrite !zext0(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ XorWidth)in V45810.
 change(Store.acc 45809%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)[::foldr orb false(Store.acc 45810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))])in V45809.
 rewrite DUTMisalignmentException.DUTMisalignmentException.fold_or_zero in V45809.
 change(Store.acc 45809%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~is_zero(Store.acc 45810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))])in V45809.
 rewrite V45809 V45810 in V45805.
 have Equal:size(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=size(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))by rewrite LeftWidth RightWidth.
 have EqValue:Store.acc 45805%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)].
 { rewrite -xor_zero_eq;last exact Equal. case:(is_zero(xorB(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V45805 |- *;exact V45805. }
 change(Store.acc 45807%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(extract 2 1(Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V45807.
 change(Store.acc 45794%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 0 0(Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V45794.
 rewrite Function in V45807.
 rewrite Function in V45794.
 rewrite V45573 V45795 V45796 V45798 V45797 V45799 V45800 V45802 V45804 V45806 V45807 V45794 EqValue Unsigned Signed.
 destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;
 cbn [DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code predicate firrtl.LoCircuit.LoCircuit.fit LoCircuit.fit LoFirrtl.ebinop_op LoFirrtl.binop_bcmp from_nat zext low extract nth sizeof_fgtyp take drop orB xorB andB];
 rewrite ?zext0;

 destruct(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)),
 ((to_Z(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) <?to_Z(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))%Z),
 ((to_Zpos(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) <?to_Zpos(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))%Z);reflexivity.
Qed.
End Actual.
Print Assumptions actual_taken.
End DUTBranchTakenArithmetic.
