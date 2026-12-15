From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import OriginalX0Assertion LoTypedNodeWidth.
From NutProof Require ReferenceMemoryAddressTypes ReferenceMemoryAddressStoreDouble ReferenceMemoryAddressArithmetic ReferenceMemoryStoreDoubleDataFacts.
From NutProof Require ReferenceMemoryAddressLoadTypes.
Module ReferenceMemoryAddressLoadArithmetic.








Theorem bare_load_sum {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 28509%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)
 (LoFirrtl.addB_ext(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have E28699:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1354 28699%num (@Eref VarOrder.T (20102%num)) Logic.eq_refl Logic.eq_refl.
 have E28698:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1355 28698%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (28699%num)) (@Eref VarOrder.T (23896%num))) Logic.eq_refl Logic.eq_refl.
 have E28509:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1356 28509%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (28698%num))) Logic.eq_refl Logic.eq_refl.
 have E23896:=NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 739 23896%num (@Eref VarOrder.T (39351%num)) Logic.eq_refl Logic.eq_refl.
 have TBase:=NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 20102%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 have TLeft:=NutProof.ReferenceMemoryAddressLoadTypes.ReferenceMemoryAddressLoadTypes.node64 view 28699%num ltac:(cbn[NutProof.ReferenceMemoryAddressLoadTypes.ReferenceMemoryAddressLoadTypes.targets64 List.In];tauto).
 have TRight:=NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 23896%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 have SLeft:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)28699%num _ 64 E28699 TLeft.
 have SRight:=typed_node_value_width choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)23896%num _ 64 E23896 TRight.
 have Left:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)28699%num 20102%num TBase E28699.
 have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)28698%num 28509%num 28699%num 23896%num E28698 E28509 TLeft TRight SLeft SRight.
 by rewrite Sum Left(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ SRight).
Qed.
Print Assumptions bare_load_sum.
End ReferenceMemoryAddressLoadArithmetic.
