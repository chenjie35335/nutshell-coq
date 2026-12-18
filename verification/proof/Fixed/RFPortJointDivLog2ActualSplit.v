From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ParameterizedRFTransitionCone.
From NutFixed Require RFPortJointDivLog2Slices.
From NutFixed Require Import FixedNutCoreModel TLBExecution.
Module RFPortJointDivLog2ActualSplit.





Lemma upper_length depth:NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth.+1-1-NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth+1=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth.
Proof.
 have Size:=f_equal size(NutFixed.RFPortJointDivLog2Slices.RFPortJointDivLog2Slices.upper_extract depth[::]).
 by rewrite size_extract /NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper size_high in Size.
Qed.
Lemma lower_length depth:NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth-1-0+1=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth.
Proof.
 have Size:=f_equal size(NutFixed.RFPortJointDivLog2Slices.RFPortJointDivLog2Slices.lower_extract depth[::]).
 by rewrite size_extract /NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.lower size_low in Size.
Qed.
Local Opaque TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:TLBExecution.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_split depth source upper lower:
 List.In(@Snode VarOrder.T upper(@Eprim_unop VarOrder.T(Uextr(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth.+1-1)(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth))(@Eref VarOrder.T source)))(LoCircuit.LoCircuit.pending FixedNutCoreModel.lo_module_0_stmts) ->
 List.In(@Snode VarOrder.T lower(@Eprim_unop VarOrder.T(Uextr(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth-1)0)(@Eref VarOrder.T source)))(LoCircuit.LoCircuit.pending FixedNutCoreModel.lo_module_0_stmts) ->
 TE.vtyp upper(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth) /\
 TE.vtyp lower(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth) /\
 Store.acc upper(TLBExecution.ActualRegisterLane.lane_store view)=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper depth(Store.acc source(TLBExecution.ActualRegisterLane.lane_store view)) /\
 Store.acc lower(TLBExecution.ActualRegisterLane.lane_store view)=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.lower depth(Store.acc source(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 move=>PU PL.
 have[UT UV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(TLBExecution.ActualFlatEdgeView.view_nodes view _ _ PU)Logic.eq_refl.
 have[LT LV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(TLBExecution.ActualFlatEdgeView.view_nodes view _ _ PL)Logic.eq_refl.
 change(TE.vtyp upper(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth.+1-1-NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth+1))in UT.
 change(TE.vtyp lower(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth-1-0+1))in LT.
 rewrite upper_length in UT. rewrite lower_length in LT.
 split;first exact UT. split;first exact LT.
 change(Store.acc upper(TLBExecution.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth.+1-1-NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth+1))(extract(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth.+1-1)(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth)(Store.acc source(TLBExecution.ActualRegisterLane.lane_store view))))in UV.
 change(Store.acc lower(TLBExecution.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth-1-0+1))(extract(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth-1)0(Store.acc source(TLBExecution.ActualRegisterLane.lane_store view))))in LV.
 rewrite upper_length NutFixed.RFPortJointDivLog2Slices.RFPortJointDivLog2Slices.upper_extract in UV. rewrite lower_length NutFixed.RFPortJointDivLog2Slices.RFPortJointDivLog2Slices.lower_extract in LV.
 have UW:size(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper depth(Store.acc source(TLBExecution.ActualRegisterLane.lane_store view)))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth by rewrite /NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper size_high.
 have LW:size(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.lower depth(Store.acc source(TLBExecution.ActualRegisterLane.lane_store view)))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth by rewrite /NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.lower size_low.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ UW)in UV. rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ LW)in LV.
 exact(conj UV LV).
Qed.
End Actual.
Print Assumptions actual_split.
End RFPortJointDivLog2ActualSplit.
