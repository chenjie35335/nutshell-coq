From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceDIVWCoreArithmetic ReferenceDIVWOperands ReferenceDIVWActualTypes ReferenceDIVWOverflowConstants SignedWordOverflowConstant Word32SignExtensionDirectCone.
Module ReferenceDIVWActualSelection.
Module Q:=ReferenceDIVWCoreArithmetic.ReferenceDIVWCoreArithmetic.
Module T:=ReferenceDIVWActualTypes.ReferenceDIVWActualTypes.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module R:=SignedWordOverflowConstant.SignedWordOverflowConstant.
Module W:=Word32SignExtensionFacts.Word32SignExtensionFacts.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Definition core left right guard:=if low 32 right==zeros 32 then ones 32
 else if is_zero guard then Q.calculate left right else R.min_word.
Definition calculate left right guard:=W.calculate(core left right guard).
Theorem actual_value {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 22723%num(L.lane_store view)=calculate(Store.acc 20102%num(L.lane_store view))(Store.acc 22466%num(L.lane_store view))(Store.acc 22734%num(L.lane_store view)).
Proof.
 have E9:=Q.equation view 9 lo_module_0_stmt_43625 Logic.eq_refl Logic.eq_refl.
 have E8:=Q.equation view 8 lo_module_0_stmt_43624 Logic.eq_refl Logic.eq_refl.
 have E20:=Q.equation view 20 lo_module_0_stmt_43636 Logic.eq_refl Logic.eq_refl.
 have E21:=Q.equation view 21 lo_module_0_stmt_43637 Logic.eq_refl Logic.eq_refl.
 have E22:=Q.equation view 22 lo_module_0_stmt_43638 Logic.eq_refl Logic.eq_refl.
 have E23:=Q.equation view 23 lo_module_0_stmt_43639 Logic.eq_refl Logic.eq_refl.
 have E24:=Q.equation view 24 lo_module_0_stmt_43640 Logic.eq_refl Logic.eq_refl.
 have E25:=Q.equation view 25 lo_module_0_stmt_43641 Logic.eq_refl Logic.eq_refl.
 have E26:=Q.equation view 26 lo_module_0_stmt_43642 Logic.eq_refl Logic.eq_refl.
 have[Left Right]:=ReferenceDIVWOperands.ReferenceDIVWOperands.actual_inputs view.
 have AType:=T.type32 view 22742%num ltac:(cbn[T.targets32 List.In];tauto).
 have BType:=T.type32 view 22740%num ltac:(cbn[T.targets32 List.In];tauto).
 have CoreType:=T.type32 view 22732%num ltac:(cbn[T.targets32 List.In];tauto).
 have[T9 V9]:=P.node_legacy _ _ _ _ _ _ _ E9 Logic.eq_refl.
 change(TE.vtyp 22730%num(V.view_types view)=Fuint 32)in T9.
 change(Store.acc 22730%num(L.lane_store view)=ones 32)in V9.
 have ResultType:=T.type32 view 22733%num ltac:(cbn[T.targets32 List.In];tauto).
 have[T8 V8]:=P.node_legacy _ _ _ _ _ _ _ E8 Logic.eq_refl.
 have[T20 V20]:=P.node_legacy _ _ _ _ _ _ _ E20 Logic.eq_refl.
 have[T21 V21]:=P.node_legacy _ _ _ _ _ _ _ E21 Logic.eq_refl.
 rewrite value_binary in V8. cbn[LoFirrtl.type_of_fexpr]in V8. rewrite BType P.value_ref P.value_literal in V8.
 change(Store.acc 22731%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(Store.acc 22740%num(L.lane_store view))(zeros 32)))in V8.
 cbn[LoFirrtl.binop_bcmp]in V8. rewrite Right !size_low !size_zeros ?maxnn ?subnn ?zext0 in V8.
 change(Store.acc 22731%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::low 32(Store.acc 22466%num(L.lane_store view))==zeros 32])in V8.
 have FitBit:forall bit,LoCircuit.LoCircuit.fit(Fuint 1)[::bit]=[::bit]by move=>[];reflexivity.
 rewrite FitBit in V8.
 rewrite P.value_mux in V20. cbn[LoFirrtl.type_of_fexpr]in T20,V20. rewrite ResultType CoreType in T20,V20.
 rewrite !P.value_ref !zext0 in V20.
 change(Store.acc 22729%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(if ~~is_zero(Store.acc 22734%num(L.lane_store view))then Store.acc 22733%num(L.lane_store view)else Store.acc 22732%num(L.lane_store view)))in V20.
 rewrite P.value_mux in V21. cbn[LoFirrtl.type_of_fexpr]in T21,V21. rewrite T9 T20 in T21,V21. rewrite !P.value_ref !zext0 in V21.
 change(Store.acc 22725%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(if ~~is_zero(Store.acc 22731%num(L.lane_store view))then Store.acc 22730%num(L.lane_store view)else Store.acc 22729%num(L.lane_store view)))in V21.
 have CoreWidth:size(Store.acc 22725%num(L.lane_store view))=32 by rewrite V21 P.fit_uint_low size_low.
 have[ExtendedType ExtendedValue]:=Word32SignExtensionDirectCone.Word32SignExtensionDirectCone.value choices phase[::](V.view_types view)(L.lane_store view)22725%num 22728%num 22727%num 22726%num 22724%num T21 CoreWidth E22 E23 E24 E25.
 have[_ Final]:=P.node_legacy _ _ _ _ _ _ _ E26 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Final. rewrite ExtendedType in Final.
 change(Store.acc 22723%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22724%num(L.lane_store view)))in Final.
 rewrite Final ExtendedValue P.fit_uint_low W.low64 V21 V8 V20 V9(Q.actual_value view)(ReferenceDIVWOverflowConstants.ReferenceDIVWOverflowConstants.result_constant view)!P.fit_uint_low /calculate /core.
 have MinKeep:low 32 R.min_word=R.min_word by rewrite -(R.minimum_width)low_size.
 case:(low 32(Store.acc 22466%num(L.lane_store view))==zeros 32);cbn[is_zero];
 case:(is_zero(Store.acc 22734%num(L.lane_store view)));rewrite ?low_ones ?MinKeep /Q.calculate ?(low_low _ (leqnn 32));reflexivity.
Qed.
Print Assumptions actual_value.
End ReferenceDIVWActualSelection.
