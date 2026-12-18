From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.

From NutFixed Require RFPortJointDivLog2HistoryBounds RFPortJointDivSkipEncodingMath.
From NutFixed Require Import FixedNutCoreModel TLBExecution.
Module RFPortJointDivActualSkip.







Ltac member:=apply RFPortJointDivLog2TopBindings.RFPortJointDivLog2TopBindings.pending;cbn[RFPortJointDivLog2TopBindings.RFPortJointDivLog2TopBindings.statements List.In];tauto.
Local Opaque TE.vtyp lo_module_0_stmts.
Theorem actual_encoding choices phase states previous inputs
 (view:TLBExecution.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 (size(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view)) = 65 /\ size(Store.acc 79716%num(TLBExecution.ActualRegisterLane.lane_store view)) = 64) ->
 TE.vtyp 79766%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 Store.acc 79766%num(TLBExecution.ActualRegisterLane.lane_store view)=RFPortJointDivSkipEncodingMath.RFPortJointDivSkipEncodingMath.encoded(Store.acc 79771%num(TLBExecution.ActualRegisterLane.lane_store view))(Store.acc 79932%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 move=>History.
 have[AT[AW AI]]:=RFPortJointDivLog2ActualTop65.RFPortJointDivLog2ActualTop65.actual_top65 choices phase states previous inputs view History.
 have[BT[BW BI]]:=RFPortJointDivLog2ActualTrees.RFPortJointDivLog2ActualTrees.branch_44717 view.
 have[OT OV]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (TLBExecution.ActualFlatEdgeView.view_nodes view 79772%num(@Eprim_binop VarOrder.T Bor(@Econst VarOrder.T(Fuint 7)(from_nat 7 64))(@Eref VarOrder.T 79932%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in OT. rewrite BT in OT.
 change(TE.vtyp 79772%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 7)in OT.
 rewrite value_binary in OV. cbn[LoFirrtl.type_of_fexpr]in OV.
 rewrite BT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in OV.
 change(Store.acc 79772%num(TLBExecution.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(RFPortJointDivSkipEncodingMath.RFPortJointDivSkipEncodingMath.add64(Store.acc 79932%num(TLBExecution.ActualRegisterLane.lane_store view))))in OV.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 7 _ (RFPortJointDivSkipEncodingMath.RFPortJointDivSkipEncodingMath.add64_width _ BW))in OV.
 have[DT DV]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (TLBExecution.ActualFlatEdgeView.view_nodes view 79770%num(@Eprim_binop VarOrder.T Bsub(@Eref VarOrder.T 79772%num)(@Eref VarOrder.T 79771%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in DT. rewrite OT AT in DT.
 change(TE.vtyp 79770%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 8)in DT.
 rewrite value_binary in DV. cbn[LoFirrtl.type_of_fexpr]in DV.
 rewrite OT AT !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in DV.
 change(Store.acc 79770%num(TLBExecution.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 8)(LoFirrtl.subB_ext(Store.acc 79772%num(TLBExecution.ActualRegisterLane.lane_store view))(Store.acc 79771%num(TLBExecution.ActualRegisterLane.lane_store view))))in DV.
 have DW:size(Store.acc 79770%num(TLBExecution.ActualRegisterLane.lane_store view))= 8 by rewrite DV ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[TT TV]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (TLBExecution.ActualFlatEdgeView.view_nodes view 79768%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 79770%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,TV. rewrite DT in TT,TV.
 change(TE.vtyp 79768%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 7)in TT.
 change(Store.acc 79768%num(TLBExecution.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(low(size(Store.acc 79770%num(TLBExecution.ActualRegisterLane.lane_store view))-1)(Store.acc 79770%num(TLBExecution.ActualRegisterLane.lane_store view))))in TV.
 rewrite DW DV OV !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (Logic.eq_refl true:7<=8)) !(low_low _ (leqnn 7))in TV.
 change(Store.acc 79768%num(TLBExecution.ActualRegisterLane.lane_store view)=RFPortJointDivSkipEncodingMath.RFPortJointDivSkipEncodingMath.difference(RFPortJointDivSkipEncodingMath.RFPortJointDivSkipEncodingMath.add64(Store.acc 79932%num(TLBExecution.ActualRegisterLane.lane_store view)))(Store.acc 79771%num(TLBExecution.ActualRegisterLane.lane_store view)))in TV.
 have TW:size(Store.acc 79768%num(TLBExecution.ActualRegisterLane.lane_store view))= 7 by rewrite TV;exact(size_low 7 _).
 have[CT CV]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (TLBExecution.ActualFlatEdgeView.view_nodes view 79769%num(@Eprim_binop VarOrder.T(Bcomp Bgeq)(@Eref VarOrder.T 79768%num)(@Econst VarOrder.T(Fuint 6)(ones 6)))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 79769%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 1)in CT.
 rewrite value_binary in CV. cbn[LoFirrtl.type_of_fexpr]in CV.
 rewrite TT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in CV.
 change(Store.acc 79769%num(TLBExecution.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bgeq(Store.acc 79768%num(TLBExecution.ActualRegisterLane.lane_store view))(ones 6)))in CV.
 unfold LoFirrtl.binop_bcmp in CV. rewrite TW size_ones in CV.
 change(Store.acc 79769%num(TLBExecution.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::geB(zext 0(Store.acc 79768%num(TLBExecution.ActualRegisterLane.lane_store view)))(zext 1(ones 6))])in CV.
 rewrite zext0 in CV.
 have CW:size[::geB(Store.acc 79768%num(TLBExecution.ActualRegisterLane.lane_store view))(zext 1(ones 6))]= 1 by reflexivity.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 1 _ CW)in CV.
 have[MT MV]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (TLBExecution.ActualFlatEdgeView.view_nodes view 79766%num(@Emux VarOrder.T(@Eref VarOrder.T 79769%num)(@Econst VarOrder.T(Fuint 6)(ones 6))(@Eref VarOrder.T 79768%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in MT. rewrite TT in MT.
 change(TE.vtyp 79766%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 7)in MT.
 split;first exact MT.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in MV. cbn[LoFirrtl.type_of_fexpr]in MV.
 rewrite TT !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal CV is_zero_singleton negbK in MV.
 rewrite ?zext0 in MV.
 change(Store.acc 79766%num(TLBExecution.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(RFPortJointDivSkipEncodingMath.RFPortJointDivSkipEncodingMath.clamp(Store.acc 79768%num(TLBExecution.ActualRegisterLane.lane_store view))))in MV.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 7 _ (RFPortJointDivSkipEncodingMath.RFPortJointDivSkipEncodingMath.clamp_width _ TW))in MV.
 by rewrite MV TV.
Qed.
Theorem actual_value choices phase states previous inputs
 (view:TLBExecution.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 (size(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view)) = 65 /\ size(Store.acc 79716%num(TLBExecution.ActualRegisterLane.lane_store view)) = 64) ->
 to_Zpos(Store.acc 79766%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivSkipMath.RFPortJointDivSkipMath.skip(RFPortJointDivLog2HistoryBounds.RFPortJointDivLog2HistoryBounds.dividend_log(TLBExecution.ActualRegisterLane.lane_store view))(RFPortJointDivLog2HistoryBounds.RFPortJointDivLog2HistoryBounds.divisor_log(TLBExecution.ActualRegisterLane.lane_store view)) /\
 to_Zpos(low 6(Store.acc 79766%num(TLBExecution.ActualRegisterLane.lane_store view)))=RFPortJointDivSkipMath.RFPortJointDivSkipMath.skip(RFPortJointDivLog2HistoryBounds.RFPortJointDivLog2HistoryBounds.dividend_log(TLBExecution.ActualRegisterLane.lane_store view))(RFPortJointDivLog2HistoryBounds.RFPortJointDivLog2HistoryBounds.divisor_log(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 move=>History.
 have[_ Encoding]:=actual_encoding choices phase states previous inputs view History.
 have[_[Width _]]:=RFPortJointDivLog2ActualTrees.RFPortJointDivLog2ActualTrees.branch_44717 view.
 have Facts:=RFPortJointDivLog2HistoryBounds.RFPortJointDivLog2HistoryBounds.actual_logs choices phase states previous inputs view History.
 have Range:=@RFPortJointDivLog2HistoryBounds.RFPortJointDivLog2HistoryBounds.dividend_range(TLBExecution.ActualRegisterLane.lane_store view)Facts.
 unfold RFPortJointDivLog2HistoryBounds.RFPortJointDivLog2HistoryBounds.dividend_log,RFPortJointDivLog2HistoryBounds.RFPortJointDivLog2HistoryBounds.divisor_log in Range|-*. rewrite Encoding.
 exact(conj(RFPortJointDivSkipEncodingMath.RFPortJointDivSkipEncodingMath.encoded_value _ _ Width Range)(RFPortJointDivSkipEncodingMath.RFPortJointDivSkipEncodingMath.encoded_low6_value _ _ Width Range)).
Qed.
Print Assumptions actual_encoding.
Print Assumptions actual_value.
End RFPortJointDivActualSkip.
