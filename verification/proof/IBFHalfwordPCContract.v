From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceBitwiseImmediateI FetchQueueFields ReferenceImmediateMuxSemantics ReferenceRFStandardSourceLeaves NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes DUTIBFIdleSelection DUTIBFControlFields.
Module IBFHalfwordPCContract.





Definition fields:seq(VarOrder.T*fgtyp):=[::(46564%num,Fuint 39);(51428%num,Fuint 39)].
Definition checked_fields:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table==Some field.2)fields|None=>false end.
Lemma canonical_fields:checked_fields=true. Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma field_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=canonical_fields. unfold checked_fields in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Definition compressed(word:bits):bool:= ~~(extract 1 0 word==[::true;true]).
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let PCType:TE.vtyp 46566%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39.
Proof. apply FetchQueueFields.FetchQueueFields.field_type;cbn[FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto. Qed.
Lemma actual_compressed:
 Store.acc 51324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::compressed(Store.acc 51300%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 have Extract:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 51527%num 51300%num 1 0(76,6)(erefl _)(erefl true).
 have TE:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,6)51527%num(@Eprim_unop VarOrder.T(Uextr 1 0)(@Eref VarOrder.T 51300%num))(erefl _)(erefl true)).
 change(TE.vtyp 51527%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2)in TE.
 have[_ Tag]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51324%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))(erefl _)(erefl true))(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Tag. cbn[LoFirrtl.type_of_fexpr]in Tag. rewrite TE Extract in Tag.
 change(Store.acc 51324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(extract 1 0(Store.acc 51300%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))[::true;true]))in Tag.
 cbn[LoFirrtl.binop_bcmp]in Tag. rewrite size_extract /= !zext0 in Tag.
 exact Tag.
Qed.
Lemma advance2:
 Store.acc 51445%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 39(LoFirrtl.addB_ext(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 2 2)).
Proof.
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51447%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,104)51447%num(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 46566%num)(@Econst VarOrder.T(Fuint 2)(from_nat 2 2)))(erefl _)(erefl true))(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add. rewrite PCType in TA,Add.
 have[TT Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51445%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,105)51445%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 51447%num))(erefl _)(erefl true))(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in TT,Tail. rewrite TA in TT,Tail.
 have Size:size(Store.acc 51447%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=40 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 51445%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(low(size(Store.acc 51447%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 51447%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Tail.
 rewrite Tail Size Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 39))(low_low _ (erefl true:39<=40)). reflexivity.
Qed.
Lemma advance4:
 Store.acc 51444%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 39(LoFirrtl.addB_ext(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4)).
Proof.
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51446%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,106)51446%num(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 46566%num)(@Econst VarOrder.T(Fuint 3)(from_nat 3 4)))(erefl _)(erefl true))(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add. rewrite PCType in TA,Add.
 have[TT Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51444%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,107)51444%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 51446%num))(erefl _)(erefl true))(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in TT,Tail. rewrite TA in TT,Tail.
 have Size:size(Store.acc 51446%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=40 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 51444%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(low(size(Store.acc 51446%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 51446%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Tail.
 rewrite Tail Size Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 39))(low_low _ (erefl true:39<=40)). reflexivity.
Qed.
Lemma increment_type id:List.In id[::51445%num;51444%num;51443%num] ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39.
Proof.
 move=>[Same|[Same|[Same|Bad]]];try contradiction;subst id.
 - have AType:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,104)51447%num(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 46566%num)(@Econst VarOrder.T(Fuint 2)[::false;true]))(erefl _)(erefl true)).
   have TType:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,105)51445%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 51447%num))(erefl _)(erefl true)).
   cbn[LoFirrtl.type_of_fexpr]in AType,TType. rewrite PCType in AType. by rewrite AType in TType.
 - have AType:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,106)51446%num(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 46566%num)(@Econst VarOrder.T(Fuint 3)[::false;false;true]))(erefl _)(erefl true)).
   have TType:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,107)51444%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 51446%num))(erefl _)(erefl true)).
   cbn[LoFirrtl.type_of_fexpr]in AType,TType. rewrite PCType in AType. by rewrite AType in TType.
 - have AType:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,104)51447%num(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 46566%num)(@Econst VarOrder.T(Fuint 2)[::false;true]))(erefl _)(erefl true)).
   have BType:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,106)51446%num(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 46566%num)(@Econst VarOrder.T(Fuint 3)[::false;false;true]))(erefl _)(erefl true)).
   have LType:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,105)51445%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 51447%num))(erefl _)(erefl true)).
   have RType:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,107)51444%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 51446%num))(erefl _)(erefl true)).
   have MType:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,108)51443%num(@Emux VarOrder.T(@Eref VarOrder.T 51324%num)(@Eref VarOrder.T 51445%num)(@Eref VarOrder.T 51444%num))(erefl _)(erefl true)).
   cbn[LoFirrtl.type_of_fexpr]in AType,BType,LType,RType,MType. rewrite PCType in AType,BType. rewrite AType in LType. rewrite BType in RType. by rewrite LType RType in MType.
Qed.
Theorem second_pc_candidate:
 Store.acc 51443%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 if compressed(Store.acc 51300%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then
 low 39(LoFirrtl.addB_ext(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 2 2))else
 low 39(LoFirrtl.addB_ext(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4)).
Proof.
 have Eq:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,108)51443%num(@Emux VarOrder.T(@Eref VarOrder.T 51324%num)(@Eref VarOrder.T 51445%num)(@Eref VarOrder.T 51444%num))(erefl _)(erefl true).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51443%num _ Eq(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(increment_type 51445%num ltac:(cbn[List.In];tauto))(increment_type 51444%num ltac:(cbn[List.In];tauto)) !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Nat.max_id maxnn subnn !zext0 actual_compressed advance2 advance4 in Value.
 rewrite Value. case:(compressed(Store.acc 51300%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low.
Qed.
Theorem second_pc_selection:
 Store.acc 51357%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 if is_zero(Store.acc 51410%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then
 (if compressed(Store.acc 51300%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then
 low 39(LoFirrtl.addB_ext(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 2 2))else
 low 39(LoFirrtl.addB_ext(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4)))
 else firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 46564%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have Eq:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,109)51357%num(@Emux VarOrder.T(@Eref VarOrder.T 51410%num)(@Eref VarOrder.T 46564%num)(@Eref VarOrder.T 51443%num))(erefl _)(erefl true).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51357%num _ Eq(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(field_type view 46564%num(Fuint 39)ltac:(cbn[fields List.In];tauto))(increment_type 51443%num ltac:(cbn[List.In];tauto)) !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Nat.max_id maxnn subnn !zext0 in Value.
 rewrite second_pc_candidate in Value. rewrite Value. case:(is_zero(Store.acc 51410%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 case:(compressed(Store.acc 51300%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low.
Qed.
Theorem normal_first_pc:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 39(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>State Mask.
 have ST:=DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view.
 have[_ Normal]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51345%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,101)51345%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 2)[::false;false])(@Eref VarOrder.T 51294%num))(erefl _)(erefl true))(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Normal. cbn[LoFirrtl.type_of_fexpr]in Normal. rewrite ST State in Normal.
 change(Store.acc 51345%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Normal.
 have MT:=DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have[_ Guard]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51334%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,100)51334%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 46488%num)(@Econst VarOrder.T(Fuint 1)[::false]))(erefl _)(erefl true))(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard. rewrite MT Mask in Guard.
 change(Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Guard.
 have RT:=field_type view 51428%num(Fuint 39)ltac:(cbn[fields List.In];tauto).
 have Payload:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(77,4)51427%num 51345%num 46566%num 51428%num 39(erefl _)(erefl true)PCType RT ltac:(by rewrite Normal).
 have PT:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,4)51427%num(@Emux VarOrder.T(@Eref VarOrder.T 51345%num)(@Eref VarOrder.T 46566%num)(@Eref VarOrder.T 51428%num))(erefl _)(erefl true)).
 cbn[LoFirrtl.type_of_fexpr]in PT. rewrite PCType RT maxnn in PT.
 have[SinkType[word[Value Sink]]]:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,5)51426%num(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51427%num))(erefl _)(erefl true).
 have Cond:LoFormalExpr.LoFormalExpr.formal_value_at choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51426%num)[::0](@Eref VarOrder.T 51334%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some[::true] by rewrite /= Guard.
 have Defined:=LoFormalExpr.LoFormalExpr.true_validif_value choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51426%num)[::](@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51427%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)[::true](Store.acc 51427%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))Cond Logic.eq_refl Logic.eq_refl.
 change(LoFormalExpr.LoFormalExpr.formal_value choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51426%num)(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51427%num))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some(Store.acc 51427%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Defined.
 rewrite Defined in Value. have Word:=Some_inj Value.
 cbn[LoFirrtl.type_of_fexpr]in SinkType,Sink. rewrite PT in SinkType,Sink.
 rewrite -Word in Sink.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(77,6)51299%num 51426%num 39(erefl _)(erefl true)SinkType)Sink Payload !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. reflexivity.
Qed.
End Actual.
Print Assumptions normal_first_pc.
Print Assumptions actual_compressed.
Print Assumptions second_pc_candidate.
Print Assumptions second_pc_selection.
End IBFHalfwordPCContract.
