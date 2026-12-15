From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require CacheFakeFlushRedirectBindings.
Module CacheFakeFlushRedirect.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac member:=apply NutProof.CacheFakeFlushRedirectBindings.CacheFakeFlushRedirectBindings.statement_pending;cbn[NutProof.CacheFakeFlushRedirectBindings.CacheFakeFlushRedirectBindings.statements List.In];tauto.
Ltac field:=apply NutProof.CacheFakeFlushRedirectBindings.CacheFakeFlushRedirectBindings.field_type;cbn[NutProof.CacheFakeFlushRedirectBindings.CacheFakeFlushRedirectBindings.typed_fields List.In];tauto.
Theorem actual_words:
 Store.acc 140%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=(if ~~is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then[::true;true]else[::false;false]) /\
 Store.acc 51613%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=(if ~~is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then[::true]else[::false]).
Proof.
 have T46599:TE.vtyp 46599%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 by field.
 have T46598:TE.vtyp 46598%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have T1861:TE.vtyp 1861%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 by field.
 have T1864:TE.vtyp 1864%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have T140:TE.vtyp 140%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 by field.
 have[_[w51585[Eval51585 E51585]]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51585%num(@Emux VarOrder.T(@Eref VarOrder.T 46584%num)(@Econst VarOrder.T(Fuint 4)[::true;true;true;true])(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member).
 change(Some(if ~~is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then[::true;true;true;true]else[::false;false;false;false])=Some w51585)in Eval51585.
 have Equal51585:=Some_inj Eval51585. subst w51585.
 change(Store.acc 51585%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(if ~~is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then[::true;true;true;true]else[::false;false;false;false]))in E51585.
 have E46599:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46599%num 51585%num 4 ltac:(member)T46599.
 have E1861:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1861%num 46599%num 4 ltac:(member)T1861.
 have[w46598[Eval46598 E46598]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 46598%num(@Econst VarOrder.T(Fuint 1)[::false])ltac:(member).
 change(Some[::false]=Some w46598)in Eval46598. have Equal46598:=Some_inj Eval46598. subst w46598.
 rewrite T46598 in E46598. change(Store.acc 46598%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in E46598.
 have E1864:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1864%num 46598%num 1 ltac:(member)T1864.
 have[T1865[w1865[Eval1865 E1865]]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1865%num(@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 1861%num))ltac:(member).
 change(TE.vtyp 1865%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T1865.
 change(Some(extract 0 0(Store.acc 1861%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some w1865)in Eval1865.
 have Equal1865:=Some_inj Eval1865. subst w1865.
 change(Store.acc 1865%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 0 0(Store.acc 1861%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in E1865.
 have[_ E1863]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 1863%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1863%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 1865%num)(@Eref VarOrder.T 1864%num))ltac:(member))Logic.eq_refl.
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E1863. cbn[LoFirrtl.type_of_fexpr]in E1863.
 rewrite T1865 T1864 in E1863. cbn[LoFirrtl.ebinop_op]in E1863. rewrite !zext0 in E1863.
 change(Store.acc 1863%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(orB(Store.acc 1865%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 1864%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in E1863.
 have[_[w1862[Eval1862 E1862]]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1862%num(@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 1863%num))ltac:(member).
 change(Some(extract 0 0(Store.acc 1863%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some w1862)in Eval1862.
 have Equal1862:=Some_inj Eval1862. subst w1862.
 change(Store.acc 1862%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 0 0(Store.acc 1863%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in E1862.
 have[_[w139[Eval139 E139]]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 139%num(@Emux VarOrder.T(@Eref VarOrder.T 1862%num)(@Econst VarOrder.T(Fuint 2)[::true;true])(@Econst VarOrder.T(Fuint 2)[::false;false]))ltac:(member).
 change(Some(if ~~is_zero(Store.acc 1862%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then[::true;true]else[::false;false])=Some w139)in Eval139.
 have Equal139:=Some_inj Eval139. subst w139.
 change(Store.acc 139%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(if ~~is_zero(Store.acc 1862%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then[::true;true]else[::false;false]))in E139.
 have E140:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 140%num 139%num 2 ltac:(member)T140.
 have[_[w51613[Eval51613 E51613]]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51613%num(@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 46599%num))ltac:(member).
 change(Some(extract 0 0(Store.acc 46599%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some w51613)in Eval51613.
 have Equal51613:=Some_inj Eval51613. subst w51613.
 change(Store.acc 51613%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 0 0(Store.acc 46599%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in E51613.
 rewrite E140 E51613 E139 E1862 E1863 E1865 E1864 E46598 E1861 E46599 E51585.
 by case:(is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Qed.
Theorem cache_flush_test:
 is_zero(extract 0 0(Store.acc 140%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. have[Cache _]:=actual_words. rewrite Cache. by case:(is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))). Qed.
Theorem response_flush_test:
 is_zero(Store.acc 51613%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. have[_ Response]:=actual_words. rewrite Response. by case:(is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))). Qed.
End Actual.
Print Assumptions cache_flush_test.
Print Assumptions response_flush_test.
End CacheFakeFlushRedirect.
