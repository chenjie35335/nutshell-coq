From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import OriginalX0Assertion LoTypedNodeWidth.
From NutProof Require ReferenceMemoryAddressTypes ReferenceMemoryAddressStoreDouble ReferenceMemoryAddressArithmetic ReferenceMemoryStoreDoubleDataFacts.
Module ReferenceMemoryAddressStoreArithmetic.







Theorem bare_double_sum {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 28159%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)
 (LoFirrtl.addB_ext(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have E28342:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1076 28342%num (@Eref VarOrder.T (20102%num)) Logic.eq_refl Logic.eq_refl.
 have E28341:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1077 28341%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (28342%num)) (@Eref VarOrder.T (23896%num))) Logic.eq_refl Logic.eq_refl.
 have E28159:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1078 28159%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (28341%num))) Logic.eq_refl Logic.eq_refl.
 have E23896:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 739 23896%num (@Eref VarOrder.T (39351%num)) Logic.eq_refl Logic.eq_refl.
 have TBase:=NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 20102%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 have TLeft:=NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 28342%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 have TRight:=NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 23896%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 have SLeft:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)28342%num _ 64 E28342 TLeft.
 have SRight:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)23896%num _ 64 E23896 TRight.
 have Left:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)28342%num 20102%num TBase E28342.
 have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)28341%num 28159%num 28342%num 23896%num E28341 E28159 TLeft TRight SLeft SRight.
 by rewrite Sum Left(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ SRight).
Qed.
Theorem active_double_sum {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 3(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 8774%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 28158%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 9127%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)
 (LoFirrtl.addB_ext(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof. move=>Pattern Valid VMoff. by rewrite(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.active_double_address view Pattern Valid VMoff)(bare_double_sum view)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. Qed.
Print Assumptions bare_double_sum.
Print Assumptions active_double_sum.
End ReferenceMemoryAddressStoreArithmetic.
