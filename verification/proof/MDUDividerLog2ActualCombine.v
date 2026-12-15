From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require MDUDividerLog2ActualBase4 MDUDividerLog2CombineMath MDUDividerCounterDriver.
Module MDUDividerLog2ActualCombine.





Lemma or_reduce word:foldr orb false word=~~is_zero word.
Proof. elim:word=>[|bit word IH] //=. by case:bit;rewrite /= ?IH. Qed.
Local Opaque TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
(* The child contracts below are induction facts for the actual finite tree;
   each application discharges them from the lower actual nodes. *)
Theorem actual_combine depth word upper upper_width hi lo flag mux out:
 TE.vtyp upper(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint upper_width ->
 TE.vtyp hi(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint depth ->TE.vtyp lo(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint depth ->
 size(Store.acc hi(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=depth ->size(Store.acc lo(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=depth ->
 is_zero(Store.acc upper(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper depth word) ->
 to_Zpos(Store.acc hi(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index depth(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper depth word) ->
 to_Zpos(Store.acc lo(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index depth(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.lower depth word) ->
 List.In(@Snode VarOrder.T flag(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T upper)))(LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) ->
 List.In(@Snode VarOrder.T mux(@Emux VarOrder.T(@Eref VarOrder.T flag)(@Eref VarOrder.T hi)(@Eref VarOrder.T lo)))(LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) ->
 List.In(@Snode VarOrder.T out(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T flag)(@Eref VarOrder.T mux)))(LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) ->
 TE.vtyp out(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint depth.+1 /\
 size(Store.acc out(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=depth.+1 /\
 to_Zpos(Store.acc out(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index depth.+1 word.
Proof.
 move=>UT HT LT HW LW Zero HV LV PF PM PO.
 have[FT FV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ PF)Logic.eq_refl.
 change(TE.vtyp flag(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in FT.
 rewrite MDUDividerCounterDriver.MDUDividerCounterDriver.value_unary in FV.
 cbn[LoFirrtl.type_of_fexpr]in FV. rewrite UT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in FV.
 change(Store.acc flag(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::foldr orb false(Store.acc upper(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))])in FV.
 rewrite or_reduce Zero in FV.
 have FlagWidth:size[::~~is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper depth word)]= 1 by reflexivity.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 1 _ FlagWidth)in FV.
 have[MT MV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ PM)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in MT. rewrite HT LT maxnn in MT.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in MV. cbn[LoFirrtl.type_of_fexpr]in MV.
 rewrite HT LT maxnn !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref FV Nat.max_id subnn !zext0 is_zero_singleton negbK in MV.
 change(Store.acc mux(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint depth)(if ~~is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper depth word)then Store.acc hi(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc lo(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in MV.
 rewrite MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.negate_mux in MV.
 have MW:size(if is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper depth word)then Store.acc lo(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc hi(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=depth.
 { case:(is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper depth word));assumption. }
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width depth _ MW)in MV.
 have[OT OV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ PO)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in OT. rewrite FT MT add1n in OT.
 split;first exact OT.
 rewrite value_binary in OV. cbn[LoFirrtl.type_of_fexpr]in OV.
 rewrite FT MT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref FV MV in OV.
 change(Store.acc out(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint depth.+1)((if is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper depth word)then Store.acc lo(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc hi(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))++[::~~is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper depth word)]))in OV.
 have CW:=NutProof.MDUDividerLog2CombineMath.MDUDividerLog2CombineMath.combine_width depth(Store.acc hi(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc lo(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(~~is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper depth word))HW LW.
 rewrite MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.negate_mux in CW.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width depth.+1 _ CW)in OV.
 rewrite OV. split;first exact CW.
 exact(NutProof.MDUDividerLog2CombineMath.MDUDividerLog2CombineMath.combine_index depth word _ _ HW LW HV LV).
Qed.
End Actual.
Print Assumptions actual_combine.
End MDUDividerLog2ActualCombine.
