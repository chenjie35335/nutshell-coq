From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require MDUDividerLog2ActualTrees MDUDividerLog2Top65Math MDUDividerLog2TopBindings MDUDividerDividendWidth MDUDividerCounterDriver.
Module MDUDividerLog2ActualTop65.







Ltac member:=apply NutProof.MDUDividerLog2TopBindings.MDUDividerLog2TopBindings.pending;cbn[NutProof.MDUDividerLog2TopBindings.MDUDividerLog2TopBindings.statements List.In];tauto.
Local Opaque TE.vtyp lo_module_0_stmts.
Theorem actual_top65 choices k states tokens stores previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 TE.vtyp 44556%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc 44556%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 to_Zpos(Store.acc 44556%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 7(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>History.
 have Width:=MDUDividerDividendWidth.MDUDividerDividendWidth.history_width choices k states tokens stores History previous inputs view.
 have[BitType Bit]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle k)[::]_ _ _ _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44716%num(@Eprim_unop VarOrder.T(Uextr 64 64)(@Eref VarOrder.T 44499%num))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 44716%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in BitType.
 change(Store.acc 44716%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 64 64(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Bit.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 1 (extract 64 64(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))ltac:(by rewrite size_extract))in Bit.
 have[LowType Low]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle k)[::]_ _ _ _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44715%num(@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T 44499%num))ltac:(member))Logic.eq_refl.
 change(Store.acc 44715%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Low.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 (extract 63 0(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))ltac:(by rewrite size_extract))in Low.
 rewrite -(@low_as_extract 64 _ Logic.eq_refl)in Low.
 have[ChildType[ChildWidth ChildValue]]:=MDUDividerLog2ActualTrees.MDUDividerLog2ActualTrees.branch_44560 view.
 rewrite Low in ChildValue.
 have[FlagType Flag]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle k)[::]_ _ _ _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44559%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 44716%num))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 44559%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in FlagType.
 rewrite MDUDividerCounterDriver.MDUDividerCounterDriver.value_unary in Flag.
 cbn[LoFirrtl.type_of_fexpr]in Flag. rewrite BitType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Bit in Flag.
 change(Store.acc 44559%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::foldr orb false(extract 64 64(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))])in Flag.
 rewrite NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.or_reduce in Flag.
 have FW:size[::~~is_zero(extract 64 64(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))]= 1 by reflexivity.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 1 _ FW)in Flag.
 have[MidType Mid]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle k)[::]_ _ _ _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44558%num(@Emux VarOrder.T(@Eref VarOrder.T 44559%num)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 44560%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in MidType. rewrite ChildType in MidType.
 change(TE.vtyp 44558%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6)in MidType.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Mid. cbn[LoFirrtl.type_of_fexpr]in Mid.
 rewrite ChildType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Flag is_zero_singleton negbK in Mid.
 rewrite ?zext0 in Mid.
 change(Store.acc 44558%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(if ~~is_zero(extract 64 64(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))then zeros 6 else Store.acc 44560%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Mid.
 rewrite MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.negate_mux in Mid.
 have MW:size(if is_zero(extract 64 64(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))then Store.acc 44560%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else zeros 6)= 6.
 { case:(is_zero(extract 64 64(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))));[exact ChildWidth|exact(size_zeros 6)]. }
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 6 _ MW)in Mid.
 have[OutType Out]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle k)[::]_ _ _ _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44556%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 44559%num)(@Eref VarOrder.T 44558%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in OutType. rewrite FlagType MidType in OutType.
 split;first exact OutType.
 rewrite value_binary in Out. cbn[LoFirrtl.type_of_fexpr]in Out.
 rewrite FlagType MidType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Flag Mid in Out.
 change(Store.acc 44556%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)((if is_zero(extract 64 64(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))then Store.acc 44560%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else zeros 6)++[::~~is_zero(extract 64 64(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))]))in Out.
 have OW:size((if is_zero(extract 64 64(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))then Store.acc 44560%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else zeros 6)++[::~~is_zero(extract 64 64(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))])= 7 by rewrite size_cat MW.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 7 _ OW)in Out.
 split;first by rewrite Out OW.
 rewrite Out to_Zpos_cat MW(NutProof.MDUDividerLog2Top65Math.MDUDividerLog2Top65Math.top65_index _ Width).
 case Zero:(is_zero(extract 64 64(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))).
 - rewrite ChildValue. change((NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 6(low 64(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))+0*2^6)%Z=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 6(low 64(Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))). ring.
 - rewrite to_Zpos_zeros. reflexivity.
Qed.
Print Assumptions actual_top65.
End MDUDividerLog2ActualTop65.
