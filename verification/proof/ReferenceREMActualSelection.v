From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceREMCoreArithmetic ReferenceREMActualTypes.
Module ReferenceREMActualSelection.





Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Definition calculate left right guard:=
 if low 64 right==zeros 64 then low 64 left
 else if is_zero guard then NutProof.ReferenceREMCoreArithmetic.ReferenceREMCoreArithmetic.calculate left right else zeros 64.
Theorem actual_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 22988%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22994%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E6:=NutProof.ReferenceREMCoreArithmetic.ReferenceREMCoreArithmetic.equation view 6 lo_module_0_stmt_43372 Logic.eq_refl Logic.eq_refl.
 have E7:=NutProof.ReferenceREMCoreArithmetic.ReferenceREMCoreArithmetic.equation view 7 lo_module_0_stmt_43373 Logic.eq_refl Logic.eq_refl.
 have E17:=NutProof.ReferenceREMCoreArithmetic.ReferenceREMCoreArithmetic.equation view 17 lo_module_0_stmt_43383 Logic.eq_refl Logic.eq_refl.
 have E18:=NutProof.ReferenceREMCoreArithmetic.ReferenceREMCoreArithmetic.equation view 18 lo_module_0_stmt_43384 Logic.eq_refl Logic.eq_refl.
 have E19:=NutProof.ReferenceREMCoreArithmetic.ReferenceREMCoreArithmetic.equation view 19 lo_module_0_stmt_43385 Logic.eq_refl Logic.eq_refl.
 have E20:=NutProof.ReferenceREMCoreArithmetic.ReferenceREMCoreArithmetic.equation view 20 lo_module_0_stmt_43386 Logic.eq_refl Logic.eq_refl.
 have LT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have RT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have[T6 V6]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E6 Logic.eq_refl.
 have[T7 V7]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E7 Logic.eq_refl.
 have[T17 V17]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E17 Logic.eq_refl.
 have[T18 V18]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E18 Logic.eq_refl.
 have[T19 V19]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E19 Logic.eq_refl.
 have[T20 V20]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E20 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite RT in T6,V6.
 change(Store.acc 23003%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V6.
 rewrite value_binary in V7. cbn[LoFirrtl.type_of_fexpr]in V7. rewrite T6 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V7.
 have BW:size(Store.acc 23003%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite V6 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 22992%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(Store.acc 23003%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(zeros 64)))in V7.
 cbn[LoFirrtl.binop_bcmp]in V7. rewrite BW ?size_zeros ?maxnn ?subnn ?zext0 in V7.
 change(Store.acc 22992%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::Store.acc 23003%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==zeros 64])in V7.
 have FitBit:forall bit,LoCircuit.LoCircuit.fit(Fuint 1)[::bit]=[::bit]by move=>[];reflexivity.
 rewrite FitBit in V7.
 have CoreType:=NutProof.ReferenceREMActualTypes.ReferenceREMActualTypes.type64 view 22993%num ltac:(cbn[NutProof.ReferenceREMActualTypes.ReferenceREMActualTypes.targets64 List.In];tauto).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V17. cbn[LoFirrtl.type_of_fexpr]in T17,V17. rewrite CoreType in T17,V17.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal !zext0 in V17.
 change(Store.acc 22990%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(if ~~is_zero(Store.acc 22994%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 64 else Store.acc 22993%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V17.
 cbn[LoFirrtl.type_of_fexpr]in T18,V18. rewrite LT in T18,V18.
 change(Store.acc 22991%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V18.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V19. cbn[LoFirrtl.type_of_fexpr]in T19,V19. rewrite T18 T17 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !zext0 in T19,V19.
 change(Store.acc 22989%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(if ~~is_zero(Store.acc 22992%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 22991%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 22990%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V19.
 cbn[LoFirrtl.type_of_fexpr]in V20. rewrite T19 in V20.
 change(Store.acc 22988%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22989%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V20.
 rewrite V20 V19 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent V7 V18 V17 V6 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(NutProof.ReferenceREMCoreArithmetic.ReferenceREMCoreArithmetic.actual_value view)/calculate.
 case:(low 64(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))==zeros 64);cbn[is_zero];
 case:(is_zero(Store.acc 22994%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));rewrite ?low_zeros /NutProof.ReferenceREMCoreArithmetic.ReferenceREMCoreArithmetic.calculate ?(low_low _ (leqnn 64));reflexivity.
Qed.
Print Assumptions actual_value.
End ReferenceREMActualSelection.
