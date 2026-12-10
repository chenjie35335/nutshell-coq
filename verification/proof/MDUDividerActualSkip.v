From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require MDUDividerLog2HistoryBounds MDUDividerSkipEncodingMath.
Module MDUDividerActualSkip.
Module B:=MDUDividerLog2TopBindings.MDUDividerLog2TopBindings.
Module H:=MDUDividerLog2HistoryBounds.MDUDividerLog2HistoryBounds.
Module E:=MDUDividerSkipEncodingMath.MDUDividerSkipEncodingMath.
Module S:=MDUDividerSkipMath.MDUDividerSkipMath.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Local Opaque TE.vtyp lo_module_0_stmts.
Theorem actual_encoding choices k states tokens stores previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 TE.vtyp 44551%num(V.view_types view)=Fuint 7 /\
 Store.acc 44551%num(L.lane_store view)=E.encoded(Store.acc 44556%num(L.lane_store view))(Store.acc 44717%num(L.lane_store view)).
Proof.
 move=>History.
 have[AT[AW AI]]:=MDUDividerLog2ActualTop65.MDUDividerLog2ActualTop65.actual_top65 choices k states tokens stores previous inputs view History.
 have[BT[BW BI]]:=MDUDividerLog2ActualTrees.MDUDividerLog2ActualTrees.branch_44717 view.
 have[OT OV]:=P.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle k)[::]_ _ _ _
 (V.view_nodes view 44557%num(@Eprim_binop VarOrder.T Bor(@Econst VarOrder.T(Fuint 7)(from_nat 7 64))(@Eref VarOrder.T 44717%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in OT. rewrite BT in OT.
 change(TE.vtyp 44557%num(V.view_types view)=Fuint 7)in OT.
 rewrite value_binary in OV. cbn[LoFirrtl.type_of_fexpr]in OV.
 rewrite BT P.value_literal P.value_ref in OV.
 change(Store.acc 44557%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(E.add64(Store.acc 44717%num(L.lane_store view))))in OV.
 rewrite(P.fit_at_width 7 _ (E.add64_width _ BW))in OV.
 have[DT DV]:=P.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle k)[::]_ _ _ _
 (V.view_nodes view 44555%num(@Eprim_binop VarOrder.T Bsub(@Eref VarOrder.T 44557%num)(@Eref VarOrder.T 44556%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in DT. rewrite OT AT in DT.
 change(TE.vtyp 44555%num(V.view_types view)=Fuint 8)in DT.
 rewrite value_binary in DV. cbn[LoFirrtl.type_of_fexpr]in DV.
 rewrite OT AT !P.value_ref in DV.
 change(Store.acc 44555%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 8)(LoFirrtl.subB_ext(Store.acc 44557%num(L.lane_store view))(Store.acc 44556%num(L.lane_store view))))in DV.
 have DW:size(Store.acc 44555%num(L.lane_store view))= 8 by rewrite DV P.fit_uint_low size_low.
 have[TT TV]:=P.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle k)[::]_ _ _ _
 (V.view_nodes view 44553%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 44555%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,TV. rewrite DT in TT,TV.
 change(TE.vtyp 44553%num(V.view_types view)=Fuint 7)in TT.
 change(Store.acc 44553%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(low(size(Store.acc 44555%num(L.lane_store view))-1)(Store.acc 44555%num(L.lane_store view))))in TV.
 rewrite DW DV OV !P.fit_uint_low !(low_low _ (Logic.eq_refl true:7<=8)) !(low_low _ (leqnn 7))in TV.
 change(Store.acc 44553%num(L.lane_store view)=E.difference(E.add64(Store.acc 44717%num(L.lane_store view)))(Store.acc 44556%num(L.lane_store view)))in TV.
 have TW:size(Store.acc 44553%num(L.lane_store view))= 7 by rewrite TV;exact(size_low 7 _).
 have[CT CV]:=P.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle k)[::]_ _ _ _
 (V.view_nodes view 44554%num(@Eprim_binop VarOrder.T(Bcomp Bgeq)(@Eref VarOrder.T 44553%num)(@Econst VarOrder.T(Fuint 6)(ones 6)))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 44554%num(V.view_types view)=Fuint 1)in CT.
 rewrite value_binary in CV. cbn[LoFirrtl.type_of_fexpr]in CV.
 rewrite TT P.value_ref P.value_literal in CV.
 change(Store.acc 44554%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bgeq(Store.acc 44553%num(L.lane_store view))(ones 6)))in CV.
 unfold LoFirrtl.binop_bcmp in CV. rewrite TW size_ones in CV.
 change(Store.acc 44554%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::geB(zext 0(Store.acc 44553%num(L.lane_store view)))(zext 1(ones 6))])in CV.
 rewrite zext0 in CV.
 have CW:size[::geB(Store.acc 44553%num(L.lane_store view))(zext 1(ones 6))]= 1 by reflexivity.
 rewrite(P.fit_at_width 1 _ CW)in CV.
 have[MT MV]:=P.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle k)[::]_ _ _ _
 (V.view_nodes view 44551%num(@Emux VarOrder.T(@Eref VarOrder.T 44554%num)(@Econst VarOrder.T(Fuint 6)(ones 6))(@Eref VarOrder.T 44553%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in MT. rewrite TT in MT.
 change(TE.vtyp 44551%num(V.view_types view)=Fuint 7)in MT.
 split;first exact MT.
 rewrite P.value_mux in MV. cbn[LoFirrtl.type_of_fexpr]in MV.
 rewrite TT !P.value_ref P.value_literal CV is_zero_singleton negbK in MV.
 rewrite ?zext0 in MV.
 change(Store.acc 44551%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(E.clamp(Store.acc 44553%num(L.lane_store view))))in MV.
 rewrite(P.fit_at_width 7 _ (E.clamp_width _ TW))in MV.
 by rewrite MV TV.
Qed.
Theorem actual_value choices k states tokens stores previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 to_Zpos(Store.acc 44551%num(L.lane_store view))=S.skip(H.dividend_log(L.lane_store view))(H.divisor_log(L.lane_store view)) /\
 to_Zpos(low 6(Store.acc 44551%num(L.lane_store view)))=S.skip(H.dividend_log(L.lane_store view))(H.divisor_log(L.lane_store view)).
Proof.
 move=>History.
 have[_ Encoding]:=actual_encoding choices k states tokens stores previous inputs view History.
 have[_[Width _]]:=MDUDividerLog2ActualTrees.MDUDividerLog2ActualTrees.branch_44717 view.
 have Facts:=H.actual_logs choices k states tokens stores previous inputs view History.
 have Range:=@H.dividend_range(L.lane_store view)Facts.
 unfold H.dividend_log,H.divisor_log in Range|-*. rewrite Encoding.
 exact(conj(E.encoded_value _ _ Width Range)(E.encoded_low6_value _ _ Width Range)).
Qed.
Print Assumptions actual_encoding.
Print Assumptions actual_value.
End MDUDividerActualSkip.
