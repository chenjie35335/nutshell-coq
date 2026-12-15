From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFBranchIndexSequentialTypes IBFHalfwordPCContract ReferenceImmediateMuxSemantics EffectiveWriteIntent ImmediatePayloadNodeSemantics ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module IBFBranchIndexSequential.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac typ:=apply NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.field_type;cbn[NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.fields List.In];tauto.
Ltac pending:=apply NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.node_pending;cbn[NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.nodes List.In];tauto.
Lemma npc_size:size(Store.acc 51298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 39.
Proof.
 have[NT[word[Value Sink]]]:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,93)51298%num(@Eref VarOrder.T 51331%num)(erefl _)(erefl true).
 by rewrite Sink -NT(NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.field_type view 51298%num(Fuint 39)ltac:(cbn[NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.fields List.In];tauto))NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma candidate_size:size(Store.acc 51330%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 39.
Proof.
 have[NT[word[Value Sink]]]:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,92)51330%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 51332%num))(erefl _)(erefl true).
 by rewrite Sink -NT(NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.field_type view 51330%num(Fuint 39)ltac:(cbn[NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.fields List.In];tauto))NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma compare_sequential:
 Store.acc 51329%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::Store.acc 51298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==Store.acc 51330%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)].
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51329%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,94)51329%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 51298%num)(@Eref VarOrder.T 51330%num))(erefl _)(erefl true))(erefl true).
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.field_type view 51298%num(Fuint 39)ltac:(cbn[NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.fields List.In];tauto))(NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.field_type view 51330%num(Fuint 39)ltac:(cbn[NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.fields List.In];tauto))in Value.
 cbn[LoFirrtl.ebinop_op LoFirrtl.binop_bcmp]in Value.
 by rewrite npc_size candidate_size /= !zext0 in Value.
Qed.
Lemma candidate_value:
 Store.acc 51330%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 39(LoFirrtl.addB_ext(Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4)).
Proof.
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51332%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,91)51332%num(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 51299%num)(@Econst VarOrder.T(Fuint 3)(from_nat 3 4)))(erefl _)(erefl true))(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Add. cbn[LoFirrtl.type_of_fexpr]in Add.
 rewrite(NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.field_type view 51299%num(Fuint 39)ltac:(cbn[NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.fields List.In];tauto))in Add.
 have[TT Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51330%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,92)51330%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 51332%num))(erefl _)(erefl true))(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Tail.
 rewrite(NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.field_type view 51332%num(Fuint 40)ltac:(cbn[NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.fields List.In];tauto))in Tail.
 have Size:size(Store.acc 51332%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 40 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 51330%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(low(size(Store.acc 51332%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 51332%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Tail.
 by rewrite Tail Size Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _(leqnn 39))(low_low _(erefl true:39<=40)).
Qed.
Lemma bor_value sink left right lb rb position:
 ReferenceAddPathTypeMembers.reference_type_position_statement position=@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T left)(@Eref VarOrder.T right))->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 TE.vtyp left(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->TE.vtyp right(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 Store.acc left(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::lb] ->Store.acc right(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::rb] ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::lb||rb].
Proof.
 move=>Row Valid LT RT Left Right.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ sink _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view position sink _ Row Valid)(erefl true).
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Left Right in Value. destruct lb,rb;exact Value.
Qed.
(* This is a consequence of the real emitted CF metadata, for every IBF
   state, including waiting/carry and halfword offset2. It does not require
   input-word alignment, a particular branch prediction, or absence of traps. *)
Theorem im32_not_branch_prediction:
 extract 1 0(Store.acc 51300%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 Store.acc 51296%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 39(LoFirrtl.addB_ext(Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4)).
Proof.
 move=>IM32 NotBranch.
 have Comp:Store.acc 51324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { by rewrite(IBFHalfwordPCContract.IBFHalfwordPCContract.actual_compressed view)/IBFHalfwordPCContract.IBFHalfwordPCContract.compressed IM32 eqxx. }
 have[_ Is32]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51328%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,95)51328%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 51324%num)(@Econst VarOrder.T(Fuint 1)[::false]))(erefl _)(erefl true))(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Is32. cbn[LoFirrtl.type_of_fexpr]in Is32.
 rewrite(NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.field_type view 51324%num(Fuint 1)ltac:(cbn[NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.fields List.In];tauto))Comp in Is32.
 change(Store.acc 51328%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Is32.
 have[b Bit]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 51325%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 51298%num)(@Eref VarOrder.T 51326%num))ltac:(pending)ltac:(typ).
 have Left:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 51323%num 51329%num 51328%num
 (Store.acc 51298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==Store.acc 51330%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))true ltac:(pending)ltac:(typ)ltac:(typ)compare_sequential Is32.
 have Right:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 51322%num 51325%num 51324%num b false ltac:(pending)ltac:(typ)ltac:(typ)Bit Comp.
 have Both:=bor_value 51321%num 51323%num 51322%num
 ((Store.acc 51298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==Store.acc 51330%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&true)(b&&false)(77,101)(erefl _)(erefl true)ltac:(typ)ltac:(typ)Left Right.
 have[_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase[::] _ _ 51296%num 51321%num 1[::false][::true](erefl 1)(erefl 1)
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,102)51296%num(@Emux VarOrder.T(@Eref VarOrder.T 51321%num)(@Econst VarOrder.T(Fuint 1)[::false])(@Econst VarOrder.T(Fuint 1)[::true]))(erefl _)(erefl true)).
 rewrite Both in Value. rewrite Value in NotBranch.
 case Equal:(Store.acc 51298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==Store.acc 51330%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))in NotBranch;last by destruct b;discriminate NotBranch.
 have Words:=eqP Equal. by rewrite Words candidate_value.
Qed.
End Actual.
Print Assumptions im32_not_branch_prediction.
End IBFBranchIndexSequential.
