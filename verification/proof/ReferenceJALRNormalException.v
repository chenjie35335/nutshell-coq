From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceMExceptionBindings ReferenceJALRGuardExclusion ReferenceJALRInstructionFields RFWriteCone MscratchWriteOwnerZero.
From NutProof Require ReferenceMException ReferenceImmediateMuxSemantics.
Module ReferenceJALRNormalException.
Module B:=ReferenceMExceptionBindings.ReferenceMExceptionBindings.
Module F:=ReferenceJALRInstructionFields.ReferenceJALRInstructionFields.
Module G:=ReferenceJALRGuardExclusion.ReferenceJALRGuardExclusion.
Module R:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module Old:=ReferenceMException.ReferenceMException.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Ltac member:=cbn[B.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma normalization_exception_clear:
 is_zero(Store.acc 32893%num(L.lane_store view))=false ->
 is_zero(Store.acc 33016%num(L.lane_store view))=true.
Proof.
 move=>Active.
 have [_ [Original _]]:=F.active_instruction view Active.
 have [T41235 E41235]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view 41235%num _ ltac:(member))Logic.eq_refl.
 have [T41234 E41234]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view 41234%num _ ltac:(member))Logic.eq_refl.
 have [T41233 E41233]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view 41233%num _ ltac:(member))Logic.eq_refl.
 have [T34919 E34919]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view 34919%num _ ltac:(member))Logic.eq_refl.
 have [_ E33016]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view 33016%num _ ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T41235,T34919.
 rewrite P.value_mux !P.value_ref !P.value_literal in E41235.
 rewrite P.value_mux !P.value_ref !P.value_literal in E34919.
 have Source:Store.acc 41235%num(L.lane_store view)=[::~~is_zero(Store.acc 34931%num(L.lane_store view))].
 { rewrite E41235. case:(is_zero(Store.acc 34931%num(L.lane_store view)));reflexivity. }
 have Fault:Store.acc 34919%num(L.lane_store view)=[::is_zero(Store.acc 34931%num(L.lane_store view))].
 { rewrite E34919. case:(is_zero(Store.acc 34931%num(L.lane_store view)));reflexivity. }
 cbn[LoFirrtl.type_of_fexpr]in T41234. rewrite T41235 in T41234.
 change(TE.vtyp 41234%num(V.view_types view)=Fuint 1)in T41234.
 rewrite P.value_ref in E41233. cbn[LoFirrtl.type_of_fexpr]in E41233.
 rewrite T41234 in E41233.
 rewrite P.value_mux !P.value_ref P.value_literal in E41234.
 rewrite P.value_mux !P.value_ref P.value_literal in E33016.
 cbn[LoFirrtl.type_of_fexpr]in E41234,E33016.
 rewrite T41235 Source in E41234.
 rewrite T34919 Fault in E33016.
 rewrite E41233 E41234 in Original.
 rewrite E33016.
 case:(is_zero(Store.acc 34920%num(L.lane_store view)))in Original *;
 case:(is_zero(Store.acc 34931%num(L.lane_store view)))in Original *;
 try reflexivity;discriminate Original.
Qed.
Lemma take_zero sink guard left right
 (Node:LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](V.view_types view)(L.lane_store view)sink(@Emux VarOrder.T(@Eref VarOrder.T guard)left right)):
 LoFormalExpr.LoFormalExpr.invalid_free(@Emux VarOrder.T(@Eref VarOrder.T guard)left right)=true ->
 is_zero(Store.acc guard(L.lane_store view))=false ->
 is_zero(LoCircuit.LoCircuit.value left(L.lane_store view)(V.view_types view))=true ->
 is_zero(Store.acc sink(L.lane_store view))=true.
Proof.
 move=>Free Guard Zero.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ Node Free.
 rewrite P.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite P.value_ref Guard in Value. rewrite Value.
 apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
 destruct(LoFirrtl.type_of_fexpr left(V.view_types view));
 destruct(LoFirrtl.type_of_fexpr right(V.view_types view));try reflexivity.
 - exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Zero).
 - exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ Zero).
Qed.
Theorem selected_exception_clear:
 is_zero(Store.acc 32893%num(L.lane_store view))=false ->
 is_zero(Store.acc 32968%num(L.lane_store view))=false ->
 is_zero(Store.acc 22228%num(L.lane_store view))=true.
Proof.
 move=>Active Success.
 have Clear33016:=normalization_exception_clear Active.
 have Guard33018:=G.excludes_row tt R.row_33018 view Logic.eq_refl ltac:(unfold R.all_rows;do 98 right;left;reflexivity) Logic.eq_refl Active.
 have Clear32891:=Old.skip view 32891%num 33018%num ((@Eref VarOrder.T (33017%num))) ((@Eref VarOrder.T (33016%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard33018) ltac:(rewrite P.value_ref;exact Clear33016).
 have SelectedZero:=take_zero 32892%num 32968%num (@Eref VarOrder.T 32891%num)(@Econst VarOrder.T(Fuint 1)[::true])
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(251,64)32892%num _ Logic.eq_refl Logic.eq_refl)
 Logic.eq_refl Success ltac:(rewrite P.value_ref;exact Clear32891).
 have Clear32866:=take_zero 32866%num 32893%num (@Eref VarOrder.T 32892%num)(@Eref VarOrder.T 32891%num)
 (B.actual_node view 32866%num _ ltac:(member))Logic.eq_refl Active ltac:(rewrite P.value_ref;exact SelectedZero).
 have Guard32868:=G.excludes_row tt R.row_32868 view Logic.eq_refl ltac:(unfold R.all_rows;do 96 right;left;reflexivity) Logic.eq_refl Active.
 have Clear32841:=Old.skip view 32841%num 32868%num ((@Eref VarOrder.T (32867%num))) ((@Eref VarOrder.T (32866%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32868) ltac:(rewrite P.value_ref;exact Clear32866).
 have Guard32843:=G.excludes_row tt R.row_32843 view Logic.eq_refl ltac:(unfold R.all_rows;do 95 right;left;reflexivity) Logic.eq_refl Active.
 have Clear32816:=Old.skip view 32816%num 32843%num ((@Eref VarOrder.T (32842%num))) ((@Eref VarOrder.T (32841%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32843) ltac:(rewrite P.value_ref;exact Clear32841).
 have Guard32818:=G.excludes_row tt R.row_32818 view Logic.eq_refl ltac:(unfold R.all_rows;do 94 right;left;reflexivity) Logic.eq_refl Active.
 have Clear32791:=Old.skip view 32791%num 32818%num ((@Eref VarOrder.T (32817%num))) ((@Eref VarOrder.T (32816%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32818) ltac:(rewrite P.value_ref;exact Clear32816).
 have Guard32793:=G.excludes_row tt R.row_32793 view Logic.eq_refl ltac:(unfold R.all_rows;do 93 right;left;reflexivity) Logic.eq_refl Active.
 have Clear32766:=Old.skip view 32766%num 32793%num ((@Eref VarOrder.T (32792%num))) ((@Eref VarOrder.T (32791%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32793) ltac:(rewrite P.value_ref;exact Clear32791).
 have Guard32768:=G.excludes_row tt R.row_32768 view Logic.eq_refl ltac:(unfold R.all_rows;do 92 right;left;reflexivity) Logic.eq_refl Active.
 have Clear32741:=Old.skip view 32741%num 32768%num ((@Eref VarOrder.T (32767%num))) ((@Eref VarOrder.T (32766%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32768) ltac:(rewrite P.value_ref;exact Clear32766).
 have Guard32743:=G.excludes_row tt R.row_32743 view Logic.eq_refl ltac:(unfold R.all_rows;do 91 right;left;reflexivity) Logic.eq_refl Active.
 have Clear32464:=Old.skip view 32464%num 32743%num ((@Eref VarOrder.T (32742%num))) ((@Eref VarOrder.T (32741%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32743) ltac:(rewrite P.value_ref;exact Clear32741).
 have Guard32400:=G.excludes_row tt R.row_32400 view Logic.eq_refl ltac:(unfold R.all_rows;do 90 right;left;reflexivity) Logic.eq_refl Active.
 have Clear32106:=Old.skip view 32106%num 32400%num ((@Eref VarOrder.T (32465%num))) ((@Eref VarOrder.T (32464%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32400) ltac:(rewrite P.value_ref;exact Clear32464).
 have Guard32041:=G.excludes_row tt R.row_32041 view Logic.eq_refl ltac:(unfold R.all_rows;do 89 right;left;reflexivity) Logic.eq_refl Active.
 have Clear31747:=Old.skip view 31747%num 32041%num ((@Eref VarOrder.T (32107%num))) ((@Eref VarOrder.T (32106%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard32041) ltac:(rewrite P.value_ref;exact Clear32106).
 have Guard31682:=G.excludes_row tt R.row_31682 view Logic.eq_refl ltac:(unfold R.all_rows;do 88 right;left;reflexivity) Logic.eq_refl Active.
 have Clear31470:=Old.skip view 31470%num 31682%num ((@Eref VarOrder.T (31748%num))) ((@Eref VarOrder.T (31747%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard31682) ltac:(rewrite P.value_ref;exact Clear31747).
 have Guard31377:=G.excludes_row tt R.row_31377 view Logic.eq_refl ltac:(unfold R.all_rows;do 87 right;left;reflexivity) Logic.eq_refl Active.
 have Clear31086:=Old.skip view 31086%num 31377%num ((@Eref VarOrder.T (31471%num))) ((@Eref VarOrder.T (31470%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard31377) ltac:(rewrite P.value_ref;exact Clear31470).
 have Guard31021:=G.excludes_row tt R.row_31021 view Logic.eq_refl ltac:(unfold R.all_rows;do 86 right;left;reflexivity) Logic.eq_refl Active.
 have Clear30823:=Old.skip view 30823%num 31021%num ((@Eref VarOrder.T (31087%num))) ((@Eref VarOrder.T (31086%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard31021) ltac:(rewrite P.value_ref;exact Clear31086).
 have Guard30795:=G.excludes_row tt R.row_30795 view Logic.eq_refl ltac:(unfold R.all_rows;do 85 right;left;reflexivity) Logic.eq_refl Active.
 have Clear30550:=Old.skip view 30550%num 30795%num ((@Eref VarOrder.T (30824%num))) ((@Eref VarOrder.T (30823%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard30795) ltac:(rewrite P.value_ref;exact Clear30823).
 have Guard30547:=G.excludes_row tt R.row_30547 view Logic.eq_refl ltac:(unfold R.all_rows;do 84 right;left;reflexivity) Logic.eq_refl Active.
 have Clear30301:=Old.skip view 30301%num 30547%num ((@Eref VarOrder.T (30551%num))) ((@Eref VarOrder.T (30550%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard30547) ltac:(rewrite P.value_ref;exact Clear30550).
 have Guard30298:=G.excludes_row tt R.row_30298 view Logic.eq_refl ltac:(unfold R.all_rows;do 83 right;left;reflexivity) Logic.eq_refl Active.
 have Clear30288:=Old.skip view 30288%num 30298%num ((@Eref VarOrder.T (30302%num))) ((@Eref VarOrder.T (30301%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard30298) ltac:(rewrite P.value_ref;exact Clear30301).
 have Guard30289:=G.excludes_row tt R.row_30289 view Logic.eq_refl ltac:(unfold R.all_rows;do 82 right;left;reflexivity) Logic.eq_refl Active.
 have Clear30274:=Old.skip view 30274%num 30289%num ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (30288%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard30289) ltac:(rewrite P.value_ref;exact Clear30288).
 have Guard30276:=G.excludes_row tt R.row_30276 view Logic.eq_refl ltac:(unfold R.all_rows;do 81 right;left;reflexivity) Logic.eq_refl Active.
 have Clear28769:=Old.skip view 28769%num 30276%num ((@Eref VarOrder.T (30275%num))) ((@Eref VarOrder.T (30274%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard30276) ltac:(rewrite P.value_ref;exact Clear30274).
 have Guard28704:=G.excludes_row tt R.row_28704 view Logic.eq_refl ltac:(unfold R.all_rows;do 64 right;left;reflexivity) Logic.eq_refl Active.
 have Clear28412:=Old.skip view 28412%num 28704%num ((@Eref VarOrder.T (28770%num))) ((@Eref VarOrder.T (28769%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard28704) ltac:(rewrite P.value_ref;exact Clear28769).
 have Guard28347:=G.excludes_row tt R.row_28347 view Logic.eq_refl ltac:(unfold R.all_rows;do 63 right;left;reflexivity) Logic.eq_refl Active.
 have Clear28101:=Old.skip view 28101%num 28347%num ((@Eref VarOrder.T (28413%num))) ((@Eref VarOrder.T (28412%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard28347) ltac:(rewrite P.value_ref;exact Clear28412).
 have Guard28098:=G.excludes_row tt R.row_28098 view Logic.eq_refl ltac:(unfold R.all_rows;do 62 right;left;reflexivity) Logic.eq_refl Active.
 have Clear27854:=Old.skip view 27854%num 28098%num ((@Eref VarOrder.T (28102%num))) ((@Eref VarOrder.T (28101%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard28098) ltac:(rewrite P.value_ref;exact Clear28101).
 have Guard27790:=G.excludes_row tt R.row_27790 view Logic.eq_refl ltac:(unfold R.all_rows;do 61 right;left;reflexivity) Logic.eq_refl Active.
 have Clear27564:=Old.skip view 27564%num 27790%num ((@Eref VarOrder.T (27855%num))) ((@Eref VarOrder.T (27854%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard27790) ltac:(rewrite P.value_ref;exact Clear27854).
 have Guard27562:=G.excludes_row tt R.row_27562 view Logic.eq_refl ltac:(unfold R.all_rows;do 60 right;left;reflexivity) Logic.eq_refl Active.
 have Clear27231:=Old.skip view 27231%num 27562%num ((@Eref VarOrder.T (27565%num))) ((@Eref VarOrder.T (27564%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard27562) ltac:(rewrite P.value_ref;exact Clear27564).
 have Guard27167:=G.excludes_row tt R.row_27167 view Logic.eq_refl ltac:(unfold R.all_rows;do 59 right;left;reflexivity) Logic.eq_refl Active.
 have Clear26847:=Old.skip view 26847%num 27167%num ((@Eref VarOrder.T (27232%num))) ((@Eref VarOrder.T (27231%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard27167) ltac:(rewrite P.value_ref;exact Clear27231).
 have Guard26844:=G.excludes_row tt R.row_26844 view Logic.eq_refl ltac:(unfold R.all_rows;do 58 right;left;reflexivity) Logic.eq_refl Active.
 have Clear24842:=Old.skip view 24842%num 26844%num ((@Eref VarOrder.T (26848%num))) ((@Eref VarOrder.T (26847%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard26844) ltac:(rewrite P.value_ref;exact Clear26847).
 have Guard24778:=G.excludes_row tt R.row_24778 view Logic.eq_refl ltac:(unfold R.all_rows;do 39 right;left;reflexivity) Logic.eq_refl Active.
 have Clear24551:=Old.skip view 24551%num 24778%num ((@Eref VarOrder.T (24843%num))) ((@Eref VarOrder.T (24842%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard24778) ltac:(rewrite P.value_ref;exact Clear24842).
 have Guard24549:=G.excludes_row tt R.row_24549 view Logic.eq_refl ltac:(unfold R.all_rows;do 38 right;left;reflexivity) Logic.eq_refl Active.
 have Clear24268:=Old.skip view 24268%num 24549%num ((@Eref VarOrder.T (24552%num))) ((@Eref VarOrder.T (24551%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard24549) ltac:(rewrite P.value_ref;exact Clear24551).
 have Guard24204:=G.excludes_row tt R.row_24204 view Logic.eq_refl ltac:(unfold R.all_rows;do 37 right;left;reflexivity) Logic.eq_refl Active.
 have Clear23908:=Old.skip view 23908%num 24204%num ((@Eref VarOrder.T (24269%num))) ((@Eref VarOrder.T (24268%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard24204) ltac:(rewrite P.value_ref;exact Clear24268).
 have Guard23905:=G.excludes_row tt R.row_23905 view Logic.eq_refl ltac:(unfold R.all_rows;do 36 right;left;reflexivity) Logic.eq_refl Active.
 have Clear22266:=Old.skip view 22266%num 23905%num ((@Eref VarOrder.T (23909%num))) ((@Eref VarOrder.T (23908%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard23905) ltac:(rewrite P.value_ref;exact Clear23908).
 have Guard21070:=G.excludes_row tt R.row_21070 view Logic.eq_refl ltac:(unfold R.all_rows;do 19 right;left;reflexivity) Logic.eq_refl Active.
 have Clear22264:=Old.skip view 22264%num 21070%num ((@Eref VarOrder.T (22267%num))) ((@Eref VarOrder.T (22266%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard21070) ltac:(rewrite P.value_ref;exact Clear22266).
 have Guard20870:=G.excludes_row tt R.row_20870 view Logic.eq_refl ltac:(unfold R.all_rows;do 18 right;left;reflexivity) Logic.eq_refl Active.
 have Clear22259:=Old.skip view 22259%num 20870%num ((@Eref VarOrder.T (22265%num))) ((@Eref VarOrder.T (22264%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard20870) ltac:(rewrite P.value_ref;exact Clear22264).
 have Guard19917:=G.excludes_row tt R.row_19917 view Logic.eq_refl ltac:(unfold R.all_rows;do 15 right;left;reflexivity) Logic.eq_refl Active.
 have Clear22253:=Old.skip view 22253%num 19917%num ((@Eref VarOrder.T (22260%num))) ((@Eref VarOrder.T (22259%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard19917) ltac:(rewrite P.value_ref;exact Clear22259).
 have Guard18992:=G.excludes_row tt R.row_18992 view Logic.eq_refl ltac:(unfold R.all_rows;do 14 right;left;reflexivity) Logic.eq_refl Active.
 have Clear22247:=Old.skip view 22247%num 18992%num ((@Eref VarOrder.T (22254%num))) ((@Eref VarOrder.T (22253%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard18992) ltac:(rewrite P.value_ref;exact Clear22253).
 have Guard18066:=G.excludes_row tt R.row_18066 view Logic.eq_refl ltac:(unfold R.all_rows;do 13 right;left;reflexivity) Logic.eq_refl Active.
 have Clear22242:=Old.skip view 22242%num 18066%num ((@Eref VarOrder.T (22248%num))) ((@Eref VarOrder.T (22247%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard18066) ltac:(rewrite P.value_ref;exact Clear22247).
 have Guard17133:=G.excludes_row tt R.row_17133 view Logic.eq_refl ltac:(unfold R.all_rows;do 12 right;left;reflexivity) Logic.eq_refl Active.
 have Clear22236:=Old.skip view 22236%num 17133%num ((@Eref VarOrder.T (22243%num))) ((@Eref VarOrder.T (22242%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard17133) ltac:(rewrite P.value_ref;exact Clear22242).
 have Guard16207:=G.excludes_row tt R.row_16207 view Logic.eq_refl ltac:(unfold R.all_rows;do 11 right;left;reflexivity) Logic.eq_refl Active.
 have Clear22230:=Old.skip view 22230%num 16207%num ((@Eref VarOrder.T (22237%num))) ((@Eref VarOrder.T (22236%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard16207) ltac:(rewrite P.value_ref;exact Clear22236).
 have Guard15276:=G.excludes_row tt R.row_15276 view Logic.eq_refl ltac:(unfold R.all_rows;do 10 right;left;reflexivity) Logic.eq_refl Active.
 have Clear22228:=Old.skip view 22228%num 15276%num ((@Eref VarOrder.T (22231%num))) ((@Eref VarOrder.T (22230%num))) ltac:(reflexivity) ltac:(member) ltac:(by rewrite Guard15276) ltac:(rewrite P.value_ref;exact Clear22230).
 exact Clear22228.
Qed.
End Actual.
Print Assumptions selected_exception_clear.
End ReferenceJALRNormalException.
