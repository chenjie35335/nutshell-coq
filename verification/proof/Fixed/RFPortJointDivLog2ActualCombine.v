From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.

From NutFixed Require RFPortJointDivLog2ActualBase4 RFPortJointDivLog2CombineMath RFPortJointDivDrive.
From NutFixed Require Import FixedNutCoreModel TLBExecution.
Module RFPortJointDivLog2ActualCombine.





Lemma or_reduce word:foldr orb false word=~~is_zero word.
Proof. elim:word=>[|bit word IH] //=. by case:bit;rewrite /= ?IH. Qed.
Local Opaque TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:TLBExecution.ActualFlatEdgeView.edge_view choices phase previous inputs states).
(* The child contracts below are induction facts for the actual finite tree;
   each application discharges them from the lower actual nodes. *)
Theorem actual_combine depth word upper upper_width hi lo flag mux out:
 TE.vtyp upper(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint upper_width ->
 TE.vtyp hi(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint depth ->TE.vtyp lo(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint depth ->
 size(Store.acc hi(TLBExecution.ActualRegisterLane.lane_store view))=depth ->size(Store.acc lo(TLBExecution.ActualRegisterLane.lane_store view))=depth ->
 is_zero(Store.acc upper(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper depth word) ->
 to_Zpos(Store.acc hi(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index depth(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper depth word) ->
 to_Zpos(Store.acc lo(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index depth(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.lower depth word) ->
 List.In(@Snode VarOrder.T flag(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T upper)))(LoCircuit.LoCircuit.pending FixedNutCoreModel.lo_module_0_stmts) ->
 List.In(@Snode VarOrder.T mux(@Emux VarOrder.T(@Eref VarOrder.T flag)(@Eref VarOrder.T hi)(@Eref VarOrder.T lo)))(LoCircuit.LoCircuit.pending FixedNutCoreModel.lo_module_0_stmts) ->
 List.In(@Snode VarOrder.T out(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T flag)(@Eref VarOrder.T mux)))(LoCircuit.LoCircuit.pending FixedNutCoreModel.lo_module_0_stmts) ->
 TE.vtyp out(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint depth.+1 /\
 size(Store.acc out(TLBExecution.ActualRegisterLane.lane_store view))=depth.+1 /\
 to_Zpos(Store.acc out(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index depth.+1 word.
Proof.
 move=>UT HT LT HW LW Zero HV LV PF PM PO.
 have[FT FV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(TLBExecution.ActualFlatEdgeView.view_nodes view _ _ PF)Logic.eq_refl.
 change(TE.vtyp flag(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 1)in FT.
 rewrite RFPortJointDivDrive.RFJointDivDrive.value_unary in FV.
 cbn[LoFirrtl.type_of_fexpr]in FV. rewrite UT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in FV.
 change(Store.acc flag(TLBExecution.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::foldr orb false(Store.acc upper(TLBExecution.ActualRegisterLane.lane_store view))])in FV.
 rewrite or_reduce Zero in FV.
 have FlagWidth:size[::~~is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper depth word)]= 1 by reflexivity.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 1 _ FlagWidth)in FV.
 have[MT MV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(TLBExecution.ActualFlatEdgeView.view_nodes view _ _ PM)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in MT. rewrite HT LT maxnn in MT.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in MV. cbn[LoFirrtl.type_of_fexpr]in MV.
 rewrite HT LT maxnn !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref FV Nat.max_id subnn !zext0 is_zero_singleton negbK in MV.
 change(Store.acc mux(TLBExecution.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint depth)(if ~~is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper depth word)then Store.acc hi(TLBExecution.ActualRegisterLane.lane_store view)else Store.acc lo(TLBExecution.ActualRegisterLane.lane_store view)))in MV.
 rewrite RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.negate_mux in MV.
 have MW:size(if is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper depth word)then Store.acc lo(TLBExecution.ActualRegisterLane.lane_store view)else Store.acc hi(TLBExecution.ActualRegisterLane.lane_store view))=depth.
 { case:(is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper depth word));assumption. }
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width depth _ MW)in MV.
 have[OT OV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(TLBExecution.ActualFlatEdgeView.view_nodes view _ _ PO)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in OT. rewrite FT MT add1n in OT.
 split;first exact OT.
 rewrite value_binary in OV. cbn[LoFirrtl.type_of_fexpr]in OV.
 rewrite FT MT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref FV MV in OV.
 change(Store.acc out(TLBExecution.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint depth.+1)((if is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper depth word)then Store.acc lo(TLBExecution.ActualRegisterLane.lane_store view)else Store.acc hi(TLBExecution.ActualRegisterLane.lane_store view))++[::~~is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper depth word)]))in OV.
 have CW:=NutFixed.RFPortJointDivLog2CombineMath.RFPortJointDivLog2CombineMath.combine_width depth(Store.acc hi(TLBExecution.ActualRegisterLane.lane_store view))(Store.acc lo(TLBExecution.ActualRegisterLane.lane_store view))(~~is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper depth word))HW LW.
 rewrite RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.negate_mux in CW.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width depth.+1 _ CW)in OV.
 rewrite OV. split;first exact CW.
 exact(NutFixed.RFPortJointDivLog2CombineMath.RFPortJointDivLog2CombineMath.combine_index depth word _ _ HW LW HV LV).
Qed.
End Actual.
Print Assumptions actual_combine.
End RFPortJointDivLog2ActualCombine.
