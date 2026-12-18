From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.

From NutFixed Require RFPortJointDivLog2ActualTrees RFPortJointDivLog2Top65Math RFPortJointDivLog2TopBindings RFPortJointDivDrive.
From NutFixed Require Import FixedNutCoreModel TLBExecution.
Module RFPortJointDivLog2ActualTop65.







Ltac member:=apply NutFixed.RFPortJointDivLog2TopBindings.RFPortJointDivLog2TopBindings.pending;cbn[NutFixed.RFPortJointDivLog2TopBindings.RFPortJointDivLog2TopBindings.statements List.In];tauto.
Local Opaque TE.vtyp lo_module_0_stmts.
Theorem actual_top65 choices phase states previous inputs
 (view:TLBExecution.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 (size(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view)) = 65 /\ size(Store.acc 79716%num(TLBExecution.ActualRegisterLane.lane_store view)) = 64) ->
 TE.vtyp 79771%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc 79771%num(TLBExecution.ActualRegisterLane.lane_store view))= 7 /\
 to_Zpos(Store.acc 79771%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 7(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 move=>History.
 have Width:=proj1 History.
 have[BitType Bit]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (TLBExecution.ActualFlatEdgeView.view_nodes view 79931%num(@Eprim_unop VarOrder.T(Uextr 64 64)(@Eref VarOrder.T 79714%num))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 79931%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 1)in BitType.
 change(Store.acc 79931%num(TLBExecution.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 64 64(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view))))in Bit.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 1 (extract 64 64(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view)))ltac:(by rewrite size_extract))in Bit.
 have[LowType Low]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (TLBExecution.ActualFlatEdgeView.view_nodes view 79930%num(@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T 79714%num))ltac:(member))Logic.eq_refl.
 change(Store.acc 79930%num(TLBExecution.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view))))in Low.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 (extract 63 0(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view)))ltac:(by rewrite size_extract))in Low.
 rewrite -(@low_as_extract 64 _ Logic.eq_refl)in Low.
 have[ChildType[ChildWidth ChildValue]]:=RFPortJointDivLog2ActualTrees.RFPortJointDivLog2ActualTrees.branch_44560 view.
 rewrite Low in ChildValue.
 have[FlagType Flag]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (TLBExecution.ActualFlatEdgeView.view_nodes view 79774%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 79931%num))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 79774%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 1)in FlagType.
 rewrite RFPortJointDivDrive.RFJointDivDrive.value_unary in Flag.
 cbn[LoFirrtl.type_of_fexpr]in Flag. rewrite BitType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Bit in Flag.
 change(Store.acc 79774%num(TLBExecution.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::foldr orb false(extract 64 64(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view)))])in Flag.
 rewrite NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.or_reduce in Flag.
 have FW:size[::~~is_zero(extract 64 64(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view)))]= 1 by reflexivity.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 1 _ FW)in Flag.
 have[MidType Mid]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (TLBExecution.ActualFlatEdgeView.view_nodes view 79773%num(@Emux VarOrder.T(@Eref VarOrder.T 79774%num)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 79775%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in MidType. rewrite ChildType in MidType.
 change(TE.vtyp 79773%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 6)in MidType.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Mid. cbn[LoFirrtl.type_of_fexpr]in Mid.
 rewrite ChildType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Flag is_zero_singleton negbK in Mid.
 rewrite ?zext0 in Mid.
 change(Store.acc 79773%num(TLBExecution.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(if ~~is_zero(extract 64 64(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view)))then zeros 6 else Store.acc 79775%num(TLBExecution.ActualRegisterLane.lane_store view)))in Mid.
 rewrite RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.negate_mux in Mid.
 have MW:size(if is_zero(extract 64 64(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view)))then Store.acc 79775%num(TLBExecution.ActualRegisterLane.lane_store view)else zeros 6)= 6.
 { case:(is_zero(extract 64 64(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view))));[exact ChildWidth|exact(size_zeros 6)]. }
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 6 _ MW)in Mid.
 have[OutType Out]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (TLBExecution.ActualFlatEdgeView.view_nodes view 79771%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 79774%num)(@Eref VarOrder.T 79773%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in OutType. rewrite FlagType MidType in OutType.
 split;first exact OutType.
 rewrite value_binary in Out. cbn[LoFirrtl.type_of_fexpr]in Out.
 rewrite FlagType MidType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Flag Mid in Out.
 change(Store.acc 79771%num(TLBExecution.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)((if is_zero(extract 64 64(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view)))then Store.acc 79775%num(TLBExecution.ActualRegisterLane.lane_store view)else zeros 6)++[::~~is_zero(extract 64 64(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view)))]))in Out.
 have OW:size((if is_zero(extract 64 64(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view)))then Store.acc 79775%num(TLBExecution.ActualRegisterLane.lane_store view)else zeros 6)++[::~~is_zero(extract 64 64(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view)))])= 7 by rewrite size_cat MW.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 7 _ OW)in Out.
 split;first by rewrite Out OW.
 rewrite Out to_Zpos_cat MW(NutFixed.RFPortJointDivLog2Top65Math.RFPortJointDivLog2Top65Math.top65_index _ Width).
 case Zero:(is_zero(extract 64 64(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view)))).
 - rewrite ChildValue. change((NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 6(low 64(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view)))+0*2^6)%Z=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 6(low 64(Store.acc 79714%num(TLBExecution.ActualRegisterLane.lane_store view)))). ring.
 - rewrite to_Zpos_zeros. reflexivity.
Qed.
Print Assumptions actual_top65.
End RFPortJointDivLog2ActualTop65.
