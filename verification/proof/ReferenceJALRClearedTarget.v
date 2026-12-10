From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceRFIndexedRead ReferenceRFIndexedReadBindings ReferenceBitwiseImmediatePaths ReferenceComparisonArithmetic ParameterizedRFTransitionCone.
Module ReferenceJALRClearedTarget.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem actual_target:
 Store.acc 33002%num(A.lane_store view)=
 [::false]++extract 63 1(low 64(LoFirrtl.addB_ext(Store.acc 20102%num(A.lane_store view))(Store.acc 23896%num(A.lane_store view)))).
Proof.
 have TS:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num
 ltac:(vm_compute;tauto).
 have[NT[word[Value Sink]]]:=M.equation view(190,111)20102%num _ Logic.eq_refl Logic.eq_refl.
 have Width:size(Store.acc 20102%num(A.lane_store view))= 64 by rewrite Sink -NT TS P.fit_uint_low size_low.
 have[T13 Alias]:=ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](V.view_types view)(A.lane_store view)33013%num 20102%num
 (M.equation view(250,112)33013%num _ Logic.eq_refl Logic.eq_refl)TS.
 rewrite -(P.fit_uint_low 64 _) (P.fit_at_width _ _ Width)in Alias.
 have TI:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 23896%num Logic.eq_refl.
 have[TA Add]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(250,113)33012%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add.
 rewrite T13 TI in TA,Add. rewrite !P.value_ref Alias in Add.
 have[_ Tail]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(250,114)33011%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Tail. rewrite TA in Tail.
 have AddWidth:size(Store.acc 33012%num(A.lane_store view))= 65 by rewrite Add P.fit_uint_low size_low.
 change(Store.acc 33011%num(A.lane_store view)=C.fit(Fuint 64)(low(size(Store.acc 33012%num(A.lane_store view))-1)(Store.acc 33012%num(A.lane_store view))))in Tail.
 rewrite AddWidth Add !P.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65))in Tail.
 have[TH High]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(250,115)33010%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 change(TE.vtyp 33010%num(V.view_types view)=Fuint 63)in TH.
 change(Store.acc 33010%num(A.lane_store view)=C.fit(Fuint 63)(extract 63 1(Store.acc 33011%num(A.lane_store view))))in High.
 rewrite Tail (P.fit_at_width _ _ (size_extract 63 1 _))in High.
 have[_ Target]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(250,116)33002%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Target. cbn[LoFirrtl.type_of_fexpr]in Target.
 rewrite TH P.value_ref P.value_literal in Target.
 change(Store.acc 33002%num(A.lane_store view)=C.fit(Fuint 64)([::false]++Store.acc 33010%num(A.lane_store view)))in Target.
 rewrite Target High. apply P.fit_at_width.
 by rewrite seq.size_cat /= size_extract.
Qed.
End Actual.
End ReferenceJALRClearedTarget.
Print Assumptions ReferenceJALRClearedTarget.actual_target.
