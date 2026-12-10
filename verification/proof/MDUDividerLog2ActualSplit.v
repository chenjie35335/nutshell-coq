From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerLog2Slices ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module MDUDividerLog2ActualSplit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=MDUDividerLog2Math.MDUDividerLog2Math.
Module S:=MDUDividerLog2Slices.MDUDividerLog2Slices.
Lemma upper_length depth:M.width depth.+1-1-M.width depth+1=M.width depth.
Proof.
 have Size:=f_equal size(S.upper_extract depth[::]).
 by rewrite size_extract /M.upper size_high in Size.
Qed.
Lemma lower_length depth:M.width depth-1-0+1=M.width depth.
Proof.
 have Size:=f_equal size(S.lower_extract depth[::]).
 by rewrite size_extract /M.lower size_low in Size.
Qed.
Local Opaque TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem actual_split depth source upper lower:
 List.In(@Snode VarOrder.T upper(@Eprim_unop VarOrder.T(Uextr(M.width depth.+1-1)(M.width depth))(@Eref VarOrder.T source)))(LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) ->
 List.In(@Snode VarOrder.T lower(@Eprim_unop VarOrder.T(Uextr(M.width depth-1)0)(@Eref VarOrder.T source)))(LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) ->
 TE.vtyp upper(V.view_types view)=Fuint(M.width depth) /\
 TE.vtyp lower(V.view_types view)=Fuint(M.width depth) /\
 Store.acc upper(L.lane_store view)=M.upper depth(Store.acc source(L.lane_store view)) /\
 Store.acc lower(L.lane_store view)=M.lower depth(Store.acc source(L.lane_store view)).
Proof.
 move=>PU PL.
 have[UT UV]:=P.node_legacy choices phase[::]_ _ _ _(V.view_nodes view _ _ PU)Logic.eq_refl.
 have[LT LV]:=P.node_legacy choices phase[::]_ _ _ _(V.view_nodes view _ _ PL)Logic.eq_refl.
 change(TE.vtyp upper(V.view_types view)=Fuint(M.width depth.+1-1-M.width depth+1))in UT.
 change(TE.vtyp lower(V.view_types view)=Fuint(M.width depth-1-0+1))in LT.
 rewrite upper_length in UT. rewrite lower_length in LT.
 split;first exact UT. split;first exact LT.
 change(Store.acc upper(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint(M.width depth.+1-1-M.width depth+1))(extract(M.width depth.+1-1)(M.width depth)(Store.acc source(L.lane_store view))))in UV.
 change(Store.acc lower(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint(M.width depth-1-0+1))(extract(M.width depth-1)0(Store.acc source(L.lane_store view))))in LV.
 rewrite upper_length S.upper_extract in UV. rewrite lower_length S.lower_extract in LV.
 have UW:size(M.upper depth(Store.acc source(L.lane_store view)))=M.width depth by rewrite /M.upper size_high.
 have LW:size(M.lower depth(Store.acc source(L.lane_store view)))=M.width depth by rewrite /M.lower size_low.
 rewrite(P.fit_at_width _ _ UW)in UV. rewrite(P.fit_at_width _ _ LW)in LV.
 exact(conj UV LV).
Qed.
End Actual.
Print Assumptions actual_split.
End MDUDividerLog2ActualSplit.
