From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFIMPredictionBitExact IBFBranchIndexSequential IBFBranchIndexSequentialTypes IBFHalfwordPCContract ReferenceImmediateMuxSemantics EffectiveWriteIntent ImmediatePayloadNodeSemantics ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module IBFIMCPredictionBitExact.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.

Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac typ:=apply NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.field_type;cbn[NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.fields List.In];tauto.
Ltac pending:=apply NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.node_pending;cbn[NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.nodes List.In];tauto.
Lemma compressed_candidate_value:
 Store.acc 51326%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 39(LoFirrtl.addB_ext(Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 2 2)).
Proof.
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51327%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,97)51327%num(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 51299%num)(@Econst VarOrder.T(Fuint 2)(from_nat 2 2)))(erefl _)(erefl true))(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Add. cbn[LoFirrtl.type_of_fexpr]in Add.
 rewrite(NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.field_type view 51299%num(Fuint 39)ltac:(cbn[NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.fields List.In];tauto))in Add.
 have[TT Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51326%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,98)51326%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 51327%num))(erefl _)(erefl true))(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Tail.
 cbn[LoFirrtl.type_of_fexpr]in TA. rewrite(NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.field_type view 51299%num(Fuint 39)ltac:(cbn[NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.fields List.In];tauto))in TA. rewrite TA in Tail.
 have Size:size(Store.acc 51327%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 40 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 51326%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(low(size(Store.acc 51327%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 51327%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Tail.
 by rewrite Tail Size Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _(leqnn 39))(low_low _(erefl true:39<=40)).
Qed.
Theorem actual_prediction_bit:
 Store.acc 51296%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~(Store.acc 51298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==
 low 39(LoFirrtl.addB_ext(Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
 (if IBFHalfwordPCContract.IBFHalfwordPCContract.compressed(Store.acc 51300%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 2 2 else from_nat 3 4)))].
Proof.
 have Comp:=IBFHalfwordPCContract.IBFHalfwordPCContract.actual_compressed view.
 case Compressed:(IBFHalfwordPCContract.IBFHalfwordPCContract.compressed(Store.acc 51300%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Comp|-*.
 - have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51327%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,97)51327%num(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 51299%num)(@Econst VarOrder.T(Fuint 2)(from_nat 2 2)))(erefl _)(erefl true))(erefl true).
   cbn[LoFirrtl.type_of_fexpr]in TA.
   rewrite(NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.field_type view 51299%num(Fuint 39)ltac:(cbn[NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.fields List.In];tauto))in TA.
   have[TT Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51326%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,98)51326%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 51327%num))(erefl _)(erefl true))(erefl true).
   cbn[LoFirrtl.type_of_fexpr]in TT. rewrite TA in TT. cbn in TT.
   have[_ Compare]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51325%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,99)51325%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 51298%num)(@Eref VarOrder.T 51326%num))(erefl _)(erefl true))(erefl true).
   rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Compare. cbn[LoFirrtl.type_of_fexpr]in Compare.
   rewrite(NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.field_type view 51298%num(Fuint 39)ltac:(cbn[NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.fields List.In];tauto))TT in Compare.
   cbn[LoFirrtl.ebinop_op LoFirrtl.binop_bcmp]in Compare.
   have Width:size(Store.acc 51326%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=39 by rewrite compressed_candidate_value size_low.
   rewrite(NutProof.IBFBranchIndexSequential.IBFBranchIndexSequential.npc_size view)Width /= !zext0 in Compare.
   have[_ Is32]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51328%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,95)51328%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 51324%num)(@Econst VarOrder.T(Fuint 1)[::false]))(erefl _)(erefl true))(erefl true).
   rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Is32. cbn[LoFirrtl.type_of_fexpr]in Is32.
   rewrite(NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.field_type view 51324%num(Fuint 1)ltac:(cbn[NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.fields List.In];tauto))Comp in Is32.
   change(Store.acc 51328%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Is32.
   have Left:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 51323%num 51329%num 51328%num
 (Store.acc 51298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==Store.acc 51330%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))false ltac:(pending)ltac:(typ)ltac:(typ)(NutProof.IBFBranchIndexSequential.IBFBranchIndexSequential.compare_sequential view)Is32.
   have Right:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 51322%num 51325%num 51324%num
 (Store.acc 51298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==Store.acc 51326%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))true ltac:(pending)ltac:(typ)ltac:(typ)Compare Comp.
   have Both:=NutProof.IBFBranchIndexSequential.IBFBranchIndexSequential.bor_value view 51321%num 51323%num 51322%num
 ((Store.acc 51298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==Store.acc 51330%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&false)
 ((Store.acc 51298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==Store.acc 51326%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&true)
 (77,101)(erefl _)(erefl true)ltac:(typ)ltac:(typ)Left Right.
   have[_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase[::] _ _ 51296%num 51321%num 1[::false][::true](erefl 1)(erefl 1)
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,102)51296%num(@Emux VarOrder.T(@Eref VarOrder.T 51321%num)(@Econst VarOrder.T(Fuint 1)[::false])(@Econst VarOrder.T(Fuint 1)[::true]))(erefl _)(erefl true)).
   rewrite Both andbF andbT orFb compressed_candidate_value in Value.
   case:(Store.acc 51298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==low 39(LoFirrtl.addB_ext(Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 2 2)))in Value|-*;exact Value.
 - apply IBFIMPredictionBitExact.IBFIMPredictionBitExact.actual_prediction_bit.
   unfold IBFHalfwordPCContract.IBFHalfwordPCContract.compressed in Compressed.
   have Equal:(extract 1 0(Store.acc 51300%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))==[::true;true])=true.
   { by case E:(extract 1 0(Store.acc 51300%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))==[::true;true])in Compressed|-*. }
   exact(eqP Equal).
Qed.
End Actual.
Print Assumptions actual_prediction_bit.
End IBFIMCPredictionBitExact.
