From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerLog2Slices ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module MDUDividerLog2ActualSplit.





Lemma upper_length depth:NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth.+1-1-NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth+1=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth.
Proof.
 have Size:=f_equal size(NutProof.MDUDividerLog2Slices.MDUDividerLog2Slices.upper_extract depth[::]).
 by rewrite size_extract /NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper size_high in Size.
Qed.
Lemma lower_length depth:NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth-1-0+1=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth.
Proof.
 have Size:=f_equal size(NutProof.MDUDividerLog2Slices.MDUDividerLog2Slices.lower_extract depth[::]).
 by rewrite size_extract /NutProof.MDUDividerLog2Math.MDUDividerLog2Math.lower size_low in Size.
Qed.
Local Opaque TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_split depth source upper lower:
 List.In(@Snode VarOrder.T upper(@Eprim_unop VarOrder.T(Uextr(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth.+1-1)(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth))(@Eref VarOrder.T source)))(LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) ->
 List.In(@Snode VarOrder.T lower(@Eprim_unop VarOrder.T(Uextr(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth-1)0)(@Eref VarOrder.T source)))(LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) ->
 TE.vtyp upper(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth) /\
 TE.vtyp lower(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth) /\
 Store.acc upper(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper depth(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc lower(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.lower depth(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>PU PL.
 have[UT UV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ PU)Logic.eq_refl.
 have[LT LV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ PL)Logic.eq_refl.
 change(TE.vtyp upper(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth.+1-1-NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth+1))in UT.
 change(TE.vtyp lower(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth-1-0+1))in LT.
 rewrite upper_length in UT. rewrite lower_length in LT.
 split;first exact UT. split;first exact LT.
 change(Store.acc upper(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth.+1-1-NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth+1))(extract(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth.+1-1)(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth)(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in UV.
 change(Store.acc lower(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth-1-0+1))(extract(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth-1)0(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in LV.
 rewrite upper_length NutProof.MDUDividerLog2Slices.MDUDividerLog2Slices.upper_extract in UV. rewrite lower_length NutProof.MDUDividerLog2Slices.MDUDividerLog2Slices.lower_extract in LV.
 have UW:size(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper depth(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth by rewrite /NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper size_high.
 have LW:size(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.lower depth(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth by rewrite /NutProof.MDUDividerLog2Math.MDUDividerLog2Math.lower size_low.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ UW)in UV. rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ LW)in LV.
 exact(conj UV LV).
Qed.
End Actual.
Print Assumptions actual_split.
End MDUDividerLog2ActualSplit.
