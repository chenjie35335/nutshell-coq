From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceDIVCoreArithmetic ReferenceDIVActualTypes ReferenceDIVOverflowConstants.
Module ReferenceDIVActualSelection.
Module R:=ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.
Module Q:=ReferenceDIVCoreArithmetic.ReferenceDIVCoreArithmetic.
Module T:=ReferenceDIVActualTypes.ReferenceDIVActualTypes.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Definition calculate left right guard:=
 if low 64 right==zeros 64 then ones 64
 else if is_zero guard then Q.calculate left right else R.erroneous_minimum.
Theorem actual_value {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 23163%num(L.lane_store view)=calculate(Store.acc 20102%num(L.lane_store view))(Store.acc 22466%num(L.lane_store view))(Store.acc 23170%num(L.lane_store view)).
Proof.
 have E6:=Q.equation view 6 lo_module_0_stmt_43200 Logic.eq_refl Logic.eq_refl.
 have E7:=Q.equation view 7 lo_module_0_stmt_43201 Logic.eq_refl Logic.eq_refl.
 have E8:=Q.equation view 8 lo_module_0_stmt_43202 Logic.eq_refl Logic.eq_refl.
 have E21:=Q.equation view 21 lo_module_0_stmt_43215 Logic.eq_refl Logic.eq_refl.
 have E22:=Q.equation view 22 lo_module_0_stmt_43216 Logic.eq_refl Logic.eq_refl.
 have E23:=Q.equation view 23 lo_module_0_stmt_43217 Logic.eq_refl Logic.eq_refl.
 have RT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have[T6 V6]:=P.node_legacy _ _ _ _ _ _ _ E6 Logic.eq_refl.
 have[T7 V7]:=P.node_legacy _ _ _ _ _ _ _ E7 Logic.eq_refl.
 have[T8 V8]:=P.node_legacy _ _ _ _ _ _ _ E8 Logic.eq_refl.
 have[T21 V21]:=P.node_legacy _ _ _ _ _ _ _ E21 Logic.eq_refl.
 have[T22 V22]:=P.node_legacy _ _ _ _ _ _ _ E22 Logic.eq_refl.
 have[T23 V23]:=P.node_legacy _ _ _ _ _ _ _ E23 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite RT in T6,V6.
 change(Store.acc 23181%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(L.lane_store view)))in V6.
 rewrite value_binary in V7. cbn[LoFirrtl.type_of_fexpr]in V7. rewrite T6 P.value_ref P.value_literal in V7.
 have BW:size(Store.acc 23181%num(L.lane_store view))=64 by rewrite V6 P.fit_uint_low size_low.
 change(Store.acc 23167%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(Store.acc 23181%num(L.lane_store view))(zeros 64)))in V7.
 cbn[LoFirrtl.binop_bcmp]in V7. rewrite BW ?size_zeros ?maxnn ?subnn ?zext0 in V7.
 change(Store.acc 23167%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::Store.acc 23181%num(L.lane_store view)==zeros 64])in V7.
 have FitBit:forall bit,LoCircuit.LoCircuit.fit(Fuint 1)[::bit]=[::bit]by move=>[];reflexivity.
 rewrite FitBit in V7.
 change(TE.vtyp 23166%num(V.view_types view)=Fuint 64)in T8.
 change(Store.acc 23166%num(L.lane_store view)=ones 64)in V8.
 have CoreType:=T.type64 view 23168%num ltac:(cbn[T.targets64 List.In];tauto).
 have ResultType:=T.type64 view 23169%num ltac:(cbn[T.targets64 List.In];tauto).
 rewrite P.value_mux in V21. cbn[LoFirrtl.type_of_fexpr]in T21,V21. rewrite CoreType ResultType in T21,V21.
 rewrite !P.value_ref !zext0 in V21.
 change(Store.acc 23165%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(if ~~is_zero(Store.acc 23170%num(L.lane_store view))then Store.acc 23169%num(L.lane_store view)else Store.acc 23168%num(L.lane_store view)))in V21.
 rewrite P.value_mux in V22. cbn[LoFirrtl.type_of_fexpr]in T22,V22. rewrite T8 T21 !P.value_ref !zext0 in T22,V22.
 change(Store.acc 23164%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(if ~~is_zero(Store.acc 23167%num(L.lane_store view))then Store.acc 23166%num(L.lane_store view)else Store.acc 23165%num(L.lane_store view)))in V22.
 cbn[LoFirrtl.type_of_fexpr]in V23. rewrite T22 in V23.
 change(Store.acc 23163%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23164%num(L.lane_store view)))in V23.
 rewrite V23 V22 P.fit_idempotent V7 V8 V21 V6 !P.fit_uint_low(Q.actual_value view)
 (ReferenceDIVOverflowConstants.ReferenceDIVOverflowConstants.result_constant view)/calculate.
 have KeepBad:low 64 R.erroneous_minimum=R.erroneous_minimum by rewrite -(R.constant_width)low_size.
 case:(low 64(Store.acc 22466%num(L.lane_store view))==zeros 64);cbn[is_zero];
 case:(is_zero(Store.acc 23170%num(L.lane_store view)));rewrite ?low_ones ?KeepBad /Q.calculate ?(low_low _ (leqnn 64));reflexivity.
Qed.
Print Assumptions actual_value.
End ReferenceDIVActualSelection.
