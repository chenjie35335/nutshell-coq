From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require MDUDividerLog2BitvectorBridge ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module MDUDividerLog2ActualBase4.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.
Lemma negate_mux bit(left right:bits):(if ~~bit then left else right)=(if bit then right else left).
Proof. by case:bit. Qed.
Local Opaque TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem actual_base4 source b3 b2 b1 mid out:
 List.In(@Snode VarOrder.T b3(@Eprim_unop VarOrder.T(Uextr 3 3)(@Eref VarOrder.T source)))(LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) ->
 List.In(@Snode VarOrder.T b2(@Eprim_unop VarOrder.T(Uextr 2 2)(@Eref VarOrder.T source)))(LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) ->
 List.In(@Snode VarOrder.T b1(@Eprim_unop VarOrder.T(Uextr 1 1)(@Eref VarOrder.T source)))(LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) ->
 List.In(@Snode VarOrder.T mid(@Emux VarOrder.T(@Eref VarOrder.T b2)(@Econst VarOrder.T(Fuint 2)[::false;true])(@Eref VarOrder.T b1)))(LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) ->
 List.In(@Snode VarOrder.T out(@Emux VarOrder.T(@Eref VarOrder.T b3)(@Econst VarOrder.T(Fuint 2)[::true;true])(@Eref VarOrder.T mid)))(LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) ->
 TE.vtyp out(V.view_types view)=Fuint 2 /\
 Store.acc out(L.lane_store view)=M.encode4(Store.acc source(L.lane_store view)).
Proof.
 move=>P3 P2 P1 PM PO.
 have[T3 E3]:=P.node_legacy choices phase[::]_ _ _ _(V.view_nodes view _ _ P3)Logic.eq_refl.
 have[T2 E2]:=P.node_legacy choices phase[::]_ _ _ _(V.view_nodes view _ _ P2)Logic.eq_refl.
 have[T1 E1]:=P.node_legacy choices phase[::]_ _ _ _(V.view_nodes view _ _ P1)Logic.eq_refl.
 change(TE.vtyp b3(V.view_types view)=Fuint 1)in T3.
 change(TE.vtyp b2(V.view_types view)=Fuint 1)in T2.
 change(TE.vtyp b1(V.view_types view)=Fuint 1)in T1.
 change(Store.acc b3(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 3 3(Store.acc source(L.lane_store view))))in E3.
 change(Store.acc b2(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 2 2(Store.acc source(L.lane_store view))))in E2.
 change(Store.acc b1(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 1 1(Store.acc source(L.lane_store view))))in E1.
 rewrite(P.fit_at_width 1 (extract 3 3(Store.acc source(L.lane_store view))) ltac:(by rewrite size_extract))in E3.
rewrite(P.fit_at_width 1 (extract 2 2(Store.acc source(L.lane_store view))) ltac:(by rewrite size_extract))in E2.
rewrite(P.fit_at_width 1 (extract 1 1(Store.acc source(L.lane_store view))) ltac:(by rewrite size_extract))in E1.
 have[TM EM]:=P.node_legacy choices phase[::]_ _ _ _(V.view_nodes view _ _ PM)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TM. rewrite T1 in TM.
 change(TE.vtyp mid(V.view_types view)=Fuint 2)in TM.
 rewrite P.value_mux in EM. cbn[LoFirrtl.type_of_fexpr]in EM.
 rewrite T1 !P.value_ref P.value_literal E2 E1 negate_mux in EM.
 change(Store.acc mid(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 2)(if is_zero(extract 2 2(Store.acc source(L.lane_store view)))then zext 1(extract 1 1(Store.acc source(L.lane_store view)))else[::false;true]))in EM.
 have WM:size(if is_zero(extract 2 2(Store.acc source(L.lane_store view)))then zext 1(extract 1 1(Store.acc source(L.lane_store view)))else[::false;true])= 2.
 { destruct(is_zero(extract 2 2(Store.acc source(L.lane_store view))));last reflexivity. by rewrite size_zext size_extract. }
 rewrite(P.fit_at_width 2 _ WM)in EM.
 have[TO EO]:=P.node_legacy choices phase[::]_ _ _ _(V.view_nodes view _ _ PO)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TO. rewrite TM in TO.
 split;first exact TO.
 rewrite P.value_mux in EO. cbn[LoFirrtl.type_of_fexpr]in EO.
 rewrite TM !P.value_ref P.value_literal E3 EM negate_mux in EO.
 rewrite ?zext0 in EO.
 change(Store.acc out(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 2)(M.encode4(Store.acc source(L.lane_store view))))in EO.
 by rewrite(P.fit_at_width 2 _ (M.encode4_width _))in EO.
Qed.
End Actual.
Print Assumptions actual_base4.
End MDUDividerLog2ActualBase4.
