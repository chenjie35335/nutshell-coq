From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import OriginalX0Assertion LoTypedNodeWidth.
From NutProof Require ReferenceMemoryAddressTypes ReferenceMemoryAddressStoreDouble ReferenceMemoryAddressArithmetic ReferenceMemoryStoreDoubleDataFacts.
Module ReferenceMemoryAddressStoresArithmetic.
From NutProof Require ReferenceMemoryAddressStoresTypes.







Theorem bare_byte_sum {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 30832%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)
 (LoFirrtl.addB_ext(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have E31015:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1142 31015%num (@Eref VarOrder.T (20102%num)) Logic.eq_refl Logic.eq_refl.
 have E31014:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1143 31014%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (31015%num)) (@Eref VarOrder.T (23896%num))) Logic.eq_refl Logic.eq_refl.
 have E30832:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1144 30832%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (31014%num))) Logic.eq_refl Logic.eq_refl.
 have E23896:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 739 23896%num (@Eref VarOrder.T (39351%num)) Logic.eq_refl Logic.eq_refl.
 have TBase:=NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 20102%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 have TLeft:=ReferenceMemoryAddressStoresTypes.ReferenceMemoryAddressStoresTypes.node64 view 31015%num ltac:(cbn[ReferenceMemoryAddressStoresTypes.ReferenceMemoryAddressStoresTypes.targets64 List.In];tauto).
 have TRight:=NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 23896%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 have SLeft:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)31015%num _ 64 E31015 TLeft.
 have SRight:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)23896%num _ 64 E23896 TRight.
 have Left:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)31015%num 20102%num TBase E31015.
 have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)31014%num 30832%num 31015%num 23896%num E31014 E30832 TLeft TRight SLeft SRight.
 by rewrite Sum Left(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ SRight).
Qed.
Theorem bare_half_sum {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 30608%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)
 (LoFirrtl.addB_ext(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have E30791:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1120 30791%num (@Eref VarOrder.T (20102%num)) Logic.eq_refl Logic.eq_refl.
 have E30790:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1121 30790%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (30791%num)) (@Eref VarOrder.T (23896%num))) Logic.eq_refl Logic.eq_refl.
 have E30608:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1122 30608%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (30790%num))) Logic.eq_refl Logic.eq_refl.
 have E23896:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 739 23896%num (@Eref VarOrder.T (39351%num)) Logic.eq_refl Logic.eq_refl.
 have TBase:=NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 20102%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 have TLeft:=ReferenceMemoryAddressStoresTypes.ReferenceMemoryAddressStoresTypes.node64 view 30791%num ltac:(cbn[ReferenceMemoryAddressStoresTypes.ReferenceMemoryAddressStoresTypes.targets64 List.In];tauto).
 have TRight:=NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 23896%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 have SLeft:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)30791%num _ 64 E30791 TLeft.
 have SRight:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)23896%num _ 64 E23896 TRight.
 have Left:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)30791%num 20102%num TBase E30791.
 have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)30790%num 30608%num 30791%num 23896%num E30790 E30608 TLeft TRight SLeft SRight.
 by rewrite Sum Left(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ SRight).
Qed.
Theorem bare_word_sum {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 30359%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)
 (LoFirrtl.addB_ext(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have E30542:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1098 30542%num (@Eref VarOrder.T (20102%num)) Logic.eq_refl Logic.eq_refl.
 have E30541:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1099 30541%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (30542%num)) (@Eref VarOrder.T (23896%num))) Logic.eq_refl Logic.eq_refl.
 have E30359:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1100 30359%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (30541%num))) Logic.eq_refl Logic.eq_refl.
 have E23896:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 739 23896%num (@Eref VarOrder.T (39351%num)) Logic.eq_refl Logic.eq_refl.
 have TBase:=NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 20102%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 have TLeft:=ReferenceMemoryAddressStoresTypes.ReferenceMemoryAddressStoresTypes.node64 view 30542%num ltac:(cbn[ReferenceMemoryAddressStoresTypes.ReferenceMemoryAddressStoresTypes.targets64 List.In];tauto).
 have TRight:=NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 23896%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 have SLeft:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)30542%num _ 64 E30542 TLeft.
 have SRight:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)23896%num _ 64 E23896 TRight.
 have Left:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)30542%num 20102%num TBase E30542.
 have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)30541%num 30359%num 30542%num 23896%num E30541 E30359 TLeft TRight SLeft SRight.
 by rewrite Sum Left(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ SRight).
Qed.
Print Assumptions bare_byte_sum.
Print Assumptions bare_half_sum.
Print Assumptions bare_word_sum.
End ReferenceMemoryAddressStoresArithmetic.
