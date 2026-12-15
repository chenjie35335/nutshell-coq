From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFBranchIndexSequential IBFBranchIndexSequentialTypes IBFHalfwordPCContract ReferenceImmediateMuxSemantics EffectiveWriteIntent ImmediatePayloadNodeSemantics ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module IBFIMPredictionBitExact.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.

Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac typ:=apply NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.field_type;cbn[NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.fields List.In];tauto.
Ltac pending:=apply NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.node_pending;cbn[NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.nodes List.In];tauto.
Theorem actual_prediction_bit:
 extract 1 0(Store.acc 51300%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 Store.acc 51296%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~(Store.acc 51298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==low 39(LoFirrtl.addB_ext(Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4)))].
Proof.
 move=>IM32.
 have Comp:Store.acc 51324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { by rewrite(IBFHalfwordPCContract.IBFHalfwordPCContract.actual_compressed view)/IBFHalfwordPCContract.IBFHalfwordPCContract.compressed IM32 eqxx. }
 have[_ Is32]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51328%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,95)51328%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 51324%num)(@Econst VarOrder.T(Fuint 1)[::false]))(erefl _)(erefl true))(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Is32. cbn[LoFirrtl.type_of_fexpr]in Is32.
 rewrite(NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.field_type view 51324%num(Fuint 1)ltac:(cbn[NutProof.IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.fields List.In];tauto))Comp in Is32.
 change(Store.acc 51328%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Is32.
 have[b Bit]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 51325%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 51298%num)(@Eref VarOrder.T 51326%num))ltac:(pending)ltac:(typ).
 have Left:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 51323%num 51329%num 51328%num
 (Store.acc 51298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==Store.acc 51330%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))true ltac:(pending)ltac:(typ)ltac:(typ)(NutProof.IBFBranchIndexSequential.IBFBranchIndexSequential.compare_sequential view)Is32.
 have Right:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 51322%num 51325%num 51324%num b false ltac:(pending)ltac:(typ)ltac:(typ)Bit Comp.
 have Both:=NutProof.IBFBranchIndexSequential.IBFBranchIndexSequential.bor_value view 51321%num 51323%num 51322%num
 ((Store.acc 51298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==Store.acc 51330%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&true)(b&&false)(77,101)(erefl _)(erefl true)ltac:(typ)ltac:(typ)Left Right.
 have[_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase[::] _ _ 51296%num 51321%num 1[::false][::true](erefl 1)(erefl 1)
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,102)51296%num(@Emux VarOrder.T(@Eref VarOrder.T 51321%num)(@Econst VarOrder.T(Fuint 1)[::false])(@Econst VarOrder.T(Fuint 1)[::true]))(erefl _)(erefl true)).
 rewrite Both in Value. rewrite -(NutProof.IBFBranchIndexSequential.IBFBranchIndexSequential.candidate_value view).
 case Equal:(Store.acc 51298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==Store.acc 51330%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))in Value|-*;destruct b;exact Value.
Qed.
Theorem actual_sequential_iff:
 extract 1 0(Store.acc 51300%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 (Store.acc 51296%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] <->
 Store.acc 51298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 39(LoFirrtl.addB_ext(Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4))).
Proof.
 move=>IM. rewrite(actual_prediction_bit IM).
 case Equal:(Store.acc 51298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==low 39(LoFirrtl.addB_ext(Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4))).
 - split;move=>_;first exact(eqP Equal). reflexivity.
 - split;first discriminate. move=>Same. rewrite Same eqxx in Equal. discriminate Equal.
Qed.
End Actual.
Print Assumptions actual_sequential_iff.
End IBFIMPredictionBitExact.
