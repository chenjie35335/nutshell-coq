From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require JALRTargetSelectionBindings DUTAddBit6Adder FetchSequentialPCStep UIntForwardingFacts ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone ReferenceRFStandardSourceLeaves.
Module JALRActualResolvedTarget.







Inductive function:=Normal|Call|Return.
Definition code f:=match f with Normal=>90|Call=>92|Return=>94 end.
Ltac member:=apply NutProof.JALRTargetSelectionBindings.JALRTargetSelectionBindings.pending;cbn[NutProof.JALRTargetSelectionBindings.JALRTargetSelectionBindings.statements List.In];tauto.
Ltac field:=apply NutProof.JALRTargetSelectionBindings.JALRTargetSelectionBindings.field_type;cbn[NutProof.JALRTargetSelectionBindings.JALRTargetSelectionBindings.fields List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_target f:
 Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(code f) ->
 Store.acc 41782%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 low 39(LoFirrtl.addB_ext(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Function.
 have FT:TE.vtyp 41617%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 by field.
 have N0:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45808%num(@Eprim_unop VarOrder.T(Uextr 3 3)(@Eref VarOrder.T 41617%num))ltac:(member).
 have[T0 V0]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N0 Logic.eq_refl.
 change(TE.vtyp 45808%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T0.
 change(Store.acc 45808%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 3 3(Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V0.
 rewrite Function in V0. have Bit3:extract 3 3(from_nat 7(code f))=[::true] by destruct f;reflexivity.
 rewrite Bit3 in V0. change(Store.acc 45808%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V0.
 have N1:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45604%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 45808%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member).
 have[T1 V1]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N1 Logic.eq_refl.
 change(TE.vtyp 45604%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T1.
 rewrite value_binary in V1. cbn[LoFirrtl.type_of_fexpr]in V1. rewrite T0 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V0 in V1.
 change(Store.acc 45604%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in V1.
 have N2:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45790%num(@Emux VarOrder.T(@Eref VarOrder.T 45604%num)(@Eref VarOrder.T 45792%num)(@Eref VarOrder.T 45791%num))ltac:(member).
 have[_ V2]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N2 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V2. cbn[LoFirrtl.type_of_fexpr]in V2.
 have TL:TE.vtyp 45792%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by field.
 have TR:TE.vtyp 45791%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65 by field.
 rewrite TL TR !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V1 in V2.
 change(Store.acc 45790%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 65)(zext 0(Store.acc 45791%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V2.
 rewrite zext0 in V2.
 have N3:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45574%num(@Eprim_unop VarOrder.T(Uextr 38 0)(@Eref VarOrder.T 45790%num))ltac:(member).
 have[_ V3]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N3 Logic.eq_refl.
 change(Store.acc 45574%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(extract 38 0(Store.acc 45790%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V3.
 have N4:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45758%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 45763%num)(@Eref VarOrder.T 45604%num))ltac:(member).
 have[_ V4]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N4 Logic.eq_refl.
 have LeftType:TE.vtyp 45763%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in V4. rewrite LeftType T1 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V1 in V4.
 cbn[LoFirrtl.ebinop_op]in V4. rewrite ?zext0 in V4.
 change(Store.acc 45758%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc 45763%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))[::false]))in V4.
 rewrite UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB andbF in V4.
 have Select:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 45567%num 45758%num 45757%num 45574%num ltac:(member)ltac:(field)ltac:(field).
 have Output:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41782%num 45567%num 39 ltac:(member)ltac:(field).
 have Bit6:extract 6 6(Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true].
 { rewrite Function. destruct f;reflexivity. }
 have Adder:=DUTAddBit6Adder.DUTAddBit6Adder.actual_adder view Bit6.
 rewrite Output Select V4 V3 V2 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite (NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 38 0 65 _ Logic.eq_refl)Adder.
 rewrite -(@low_as_extract 39 _ Logic.eq_refl) !(low_low _ (leqnn 39)).
 reflexivity.
Qed.
End Actual.
Print Assumptions actual_target.
End JALRActualResolvedTarget.
